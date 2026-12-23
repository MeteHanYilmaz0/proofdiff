"""Compare the parsed statements and proof bodies of standalone Lean theorems."""

import argparse
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SUPPORTED_VERSION = re.compile(r"Lean \(version 4\.33\.1(?:,|\))")
LIMIT = 256 * 1024
NOTE = "Source syntax and compiled-type display comparison; this is not a proof of logical equivalence."


class CompareError(Exception):
    pass


def proc(args, workdir=ROOT, env=None):
    return subprocess.run(
        args, cwd=workdir, env=env, capture_output=True,
        text=True, encoding="utf-8", errors="replace", timeout=25,
    )


def tool_info(lean):
    version = proc([lean, "--version"])
    if version.returncode or not SUPPORTED_VERSION.search(version.stdout):
        raise CompareError("requires Lean 4.33.1; set --lean to a matching executable")
    prefix = proc([lean, "--print-prefix"])
    if prefix.returncode or not prefix.stdout.strip():
        raise CompareError("Lean did not report a usable system root")
    env = {key: value for key, value in os.environ.items() if not key.startswith("LEAN_")}
    env["LEAN_SYSROOT"] = prefix.stdout.strip()
    return version.stdout.strip(), env


def snapshot(source, dest):
    if source.suffix.lower() != ".lean":
        raise CompareError("both inputs must be .lean files")
    with source.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise CompareError("each input must be at most 256 KiB")
    data.decode("utf-8", errors="strict")
    dest.write_bytes(data)
    return sha256(data).hexdigest()


def scan(lean, env, path):
    completed = proc([lean, "--run", "Scan.lean", str(path)], env=env)
    if completed.returncode:
        raise CompareError(f"Lean AST scanner failed: {(completed.stderr + completed.stdout).strip()}")
    try:
        data = json.loads(completed.stdout)
    except ValueError:
        raise CompareError("Lean AST scanner did not return JSON") from None
    names = set()
    for item in data["theorems"]:
        if item["name"] in names:
            data["unsupported"].append({"line": item["line"], "reason": "duplicate theorem name"})
        names.add(item["name"])
    return data


def compile_file(lean, env, path):
    completed = proc(
        [lean, "-DwarningAsError=true", "-o", f"{path.stem}.olean", path.name],
        workdir=path.parent, env=env,
    )
    return {
        "status": "passed" if completed.returncode == 0 else "failed",
        "exit_code": completed.returncode,
        "diagnostics": "\n".join(s.strip() for s in (completed.stdout, completed.stderr) if s.strip()),
    }


def read_compiled_types(lean, env, path, names):
    if not names:
        return {}
    completed = proc(
        [lean, "--run", "Scan.lean", "types", str(path.parent), path.stem, *names],
        env=env,
    )
    if completed.returncode:
        raise CompareError(f"could not read checked Lean declarations: {(completed.stderr + completed.stdout).strip()}")
    try:
        types = json.loads(completed.stdout)
        if types.keys() != set(names):
            raise ValueError("checked theorem names did not match")
    except (ValueError, AttributeError):
        raise CompareError("Lean did not return the expected compiled theorem types") from None
    return types


def view(item, definition):
    return {**{k: item[k] for k in ("line", "statement", "proof")}, "compiled_type": definition} if item else None


def piece_diff(old, new, key, before_path, after_path):
    ab = old[key] if old else ""
    bb = new[key] if new else ""
    a = f"{before_path}:{old['line']} ({key})" if old else "/dev/null"
    b = f"{after_path}:{new['line']} ({key})" if new else "/dev/null"
    return "\n".join(unified_diff(ab.splitlines(), bb.splitlines(), a, b, lineterm=""))


def compare(before, after, labels, types, selected):
    left = {item["name"]: item for item in before}
    right = {item["name"]: item for item in after}
    items = []
    names = left.keys() | right.keys()
    for name in sorted(names if selected is None else names & {selected}):
        x, y = left.get(name), right.get(name)
        a, b = types["before"].get(name), types["after"].get(name)
        changes = []
        if x is None:
            changes = ["added"]
        elif y is None:
            changes = ["removed"]
        else:
            if x["statement_ast"] != y["statement_ast"]:
                changes.append("statement")
            if x["proof_ast"] != y["proof_ast"]:
                changes.append("proof")
            if not changes and any(x[k] != y[k] for k in ("statement", "proof")):
                changes.append("trivia")
        items.append({
            "name": name, "before": view(x, a), "after": view(y, b), "changes": changes,
            "compiled_changes": [key for key in ("binders", "conclusion") if a[key] != b[key]] if a and b else [],
            "statement_diff": piece_diff(x, y, "statement", *labels),
            "proof_diff": piece_diff(x, y, "proof", *labels),
        })
    return items


def run(before, after, lean, selected):
    version, env = tool_info(lean)
    labels = "before/" + before.name, "after/" + after.name
    report = {
        "note": NOTE, "lean_version": version, "inputs": dict(zip(("before", "after"), labels)),
        "compile": {}, "unsupported": {}, "theorems": [], "selection": None, "input_sha256": {},
    }
    with TemporaryDirectory(prefix="proofdiff-") as d:
        root = Path(d)
        files = {"before": (before, root / "Before.lean"), "after": (after, root / "After.lean")}
        parsed = {}
        for side, (source, path) in files.items():
            report["input_sha256"][side] = snapshot(source, path)
            parsed[side] = scan(lean, env, path)
            report["unsupported"][side] = parsed[side]["unsupported"]
            report["compile"][side] = (
                {"status": "not-run", "reason": "input outside the supported standalone syntax"}
                if parsed[side]["unsupported"] else compile_file(lean, env, path)
            )
        if any(x["status"] == "failed" for x in report["compile"].values()):
            return report, 1
        if any(report["unsupported"].values()):
            return report, 3
        names = {side: sorted(entry["name"] for entry in data["theorems"]) for side, data in parsed.items()}
        picked = names if selected is None else {
            side: [selected] if selected in available else [] for side, available in names.items()
        }
        types = {side: read_compiled_types(lean, env, path, picked[side]) for side, (_, path) in files.items()}
        report["theorems"] = compare(
            parsed["before"]["theorems"], parsed["after"]["theorems"], labels, types, selected,
        )
        if selected is not None:
            report["selection"] = {"name": selected, **{side: bool(hits) for side, hits in picked.items()}}
            if not all(picked.values()):
                return report, 4
        return report, 0


def print_report(report):
    print(report["lean_version"])
    for side, result in report["compile"].items():
        print(f"{side}: {report['inputs'][side]} — Lean {result['status']}")
        if result.get("diagnostics"):
            print(result["diagnostics"])
        for issue in report["unsupported"][side]:
            print(f"  line {issue['line']}: {issue['reason']}")
    selected = report["selection"]
    if selected:
        for side in ("before", "after"):
            if not selected[side]:
                print(f"{side}: requested theorem {selected['name']} not found")
    for theorem in report["theorems"]:
        print(f"\n{theorem['name']} [{', '.join(theorem['changes']) or 'unchanged'}]")
        if theorem["compiled_changes"]:
            print("  Lean compiled type display changed: " + ", ".join(theorem["compiled_changes"]))
        elif theorem["before"] and theorem["after"]:
            print("  Lean compiled type display unchanged.")
        for side in ("before", "after"):
            if theorem[side]:
                checked = theorem[side]["compiled_type"]
                binders = "; ".join(f"{b['name']} : {b['type']} ({b['mode']} {b['role']})" for b in checked["binders"])
                print(f"  {side}: binders: {binders or '(none)'} | conclusion: {checked['conclusion']}")
        for key in ("statement_diff", "proof_diff"):
            if theorem[key]:
                print(theorem[key])
    print(f"\n{report['note']}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--theorem", help="select one exact theorem name, e.g. keep or Demo.keep")
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(argv)
    lean = str(Path(args.lean).resolve()) if os.path.sep in args.lean else args.lean
    try:
        report, code = run(args.before, args.after, lean, args.theorem)
    except FileNotFoundError as exc:
        print(f"proofdiff: missing input or Lean 4.33.1 executable: {exc.filename}", file=sys.stderr)
        return 2
    except (CompareError, OSError, UnicodeError, subprocess.TimeoutExpired) as exc:
        print(f"proofdiff: {exc}", file=sys.stderr)
        return 2
    if args.as_json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print_report(report)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
