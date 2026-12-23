"""Tests run the public CLI against real Lean; provide --lean via LEAN_BIN."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")
FILE_BEFORE = ROOT / "examples" / "Before.lean"
FILE_AFTER = ROOT / "examples" / "After.lean"


@unittest.skipUnless(LEAN, "real Lean compiler not found; set LEAN_BIN to Lean 4.33.1")
class ProofDiffTest(unittest.TestCase):
    def cli(self, before, after, *args):
        return subprocess.run(
            [sys.executable, str(ROOT / "proofdiff.py"), str(before), str(after), "--lean", LEAN, *args],
            capture_output=True, text=True, timeout=40, cwd=ROOT,
        )

    def compare(self, before, after, *args):
        with tempfile.TemporaryDirectory() as d:
            a, b = Path(d) / "Before.lean", Path(d) / "After.lean"
            a.write_text(before, encoding="utf-8")
            b.write_text(after, encoding="utf-8")
            return self.cli(a, b, "--json", *args)

    def test_exact_statement_diff_and_separate_body_change(self):
        result = self.cli(FILE_BEFORE, FILE_AFTER, "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertIn("Lean (version 4.", report["lean_version"])
        self.assertEqual(report["compile"]["before"]["status"], "passed")
        self.assertEqual(report["compile"]["after"]["status"], "passed")
        changes = {item["name"]: item for item in report["theorems"]}
        statement = changes["keepAddZero"]
        self.assertEqual(statement["changes"], ["statement"])
        self.assertEqual(statement["before"]["line"], 2)
        self.assertEqual(statement["after"]["line"], 2)
        self.assertIn("-theorem keepAddZero (n : Nat) (_h : n ≥ 0)", statement["statement_diff"])
        self.assertIn("+theorem keepAddZero (n : Nat) (_h : n > 0)", statement["statement_diff"])
        self.assertEqual(statement["proof_diff"], "")
        self.assertEqual(statement["compiled_changes"], ["binders"])
        self.assertEqual(statement["before"]["compiled_type"]["binders"][-1],
                         {"name": "_h", "type": "n ≥ 0", "role": "assumption", "mode": "explicit"})
        self.assertEqual(statement["after"]["compiled_type"]["binders"][-1]["type"], "n > 0")
        self.assertEqual(statement["before"]["compiled_type"]["conclusion"], "n + 0 = n")
        self.assertEqual(changes["proofEdit"]["compiled_changes"], [])
        self.assertEqual(changes["proofEdit"]["changes"], ["proof"])
        self.assertIn("+  exact Nat.add_zero n", changes["proofEdit"]["proof_diff"])
        self.assertEqual(changes["proofEdit"]["statement_diff"], "")

    def test_comments_and_whitespace_are_not_ast_changes(self):
        a = "theorem demo (n : Nat) : n = n := by\n  rfl\n"
        b = "theorem demo  (n : Nat) /- context -/ : n = n := by\n  /- note -/ rfl\n"
        result = self.compare(a, b)
        self.assertEqual(result.returncode, 0, result.stderr)
        item = json.loads(result.stdout)["theorems"][0]
        self.assertEqual(item["changes"], ["trivia"])

    def test_failed_lean_input_cannot_be_reported_as_verified(self):
        a = "theorem demo : 1 = 1 := by rfl\n"
        result = self.compare(a, "theorem demo : 1 = 2 := by rfl\n")
        self.assertEqual(result.returncode, 1, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["compile"]["before"]["status"], "passed")
        self.assertEqual(report["compile"]["after"]["status"], "failed")
        self.assertEqual(report["theorems"], [])

    def test_sorry_is_rejected(self):
        a = "theorem honest : 1 = 1 := by rfl\n"
        result = self.compare(a, "theorem honest : 1 = 2 := by sorry\n")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("sorry", result.stdout)

    def test_unsupported_scope_commands_never_look_fully_checked(self):
        a = "section A\ntheorem scoped : True := by trivial\nend A\n"
        result = self.compare(a, a)
        self.assertEqual(result.returncode, 3, result.stderr)
        report = json.loads(result.stdout)
        self.assertTrue(report["unsupported"]["before"])
        self.assertTrue(report["unsupported"]["after"])
        self.assertEqual(report["theorems"], [])

    def test_namespace_selection_reads_the_exact_compiled_declaration(self):
        before = ("theorem keep : True := by trivial\n"
                  "namespace A\ntheorem keep (n : Nat) : n = n := by rfl\nend A\n")
        after = before.replace("n = n", "n + 0 = n")
        result = self.compare(before, after, "--theorem", "A.keep")
        self.assertEqual(result.returncode, 0, result.stderr or result.stdout)
        report = json.loads(result.stdout)
        self.assertEqual(report["selection"], {"name": "A.keep", "before": True, "after": True})
        [item] = report["theorems"]
        self.assertEqual(item["compiled_changes"], ["conclusion"])
        self.assertEqual(item["before"]["compiled_type"]["conclusion"], "n = n")
        self.assertEqual(item["after"]["compiled_type"]["conclusion"], "n + 0 = n")

    def test_namespace_rename_is_not_a_short_name_match(self):
        a = "namespace A\ntheorem keep : True := by trivial\nend A\n"
        result = self.compare(a, a.replace("A", "B"), "--theorem", "A.keep")
        self.assertEqual(result.returncode, 4, result.stderr or result.stdout)
        self.assertEqual(json.loads(result.stdout)["theorems"][0]["changes"], ["removed"])

    def test_unsupported_namespace_forms_fail_closed(self):
        for source in ("namespace A\nend B", "namespace A", "end A", "namespace A.B\nend A.B",
                       "namespace A\nnamespace B\nend B\nend A", "namespace A\nend",
                       "theorem «A.keep» : True := by trivial", "namespace _root_\nend _root_"):
            with self.subTest(source=source):
                result = self.compare(source + "\n", "")
                self.assertEqual(result.returncode, 3, result.stderr or result.stdout)
                report = json.loads(result.stdout)
                self.assertEqual(report["compile"]["before"]["status"], "not-run")
                self.assertEqual(report["theorems"], [])

    def test_added_and_removed_names(self):
        a = "theorem first : True := by trivial\n"
        b = "theorem second : True := by trivial\n"
        result = self.compare(a, b)
        self.assertEqual(result.returncode, 0, result.stderr)
        items = {item["name"]: item["changes"] for item in json.loads(result.stdout)["theorems"]}
        self.assertEqual(items, {"first": ["removed"], "second": ["added"]})

    def test_selected_exact_name_distinguishes_conclusion(self):
        a = "theorem selected (n : Nat) : n + 0 = n := by rfl\n"
        b = "theorem selected (n : Nat) : n = n := by rfl\n"
        result = self.compare(a, b, "--theorem", "selected")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["selection"], {"name": "selected", "before": True, "after": True})
        self.assertEqual(report["theorems"][0]["compiled_changes"], ["conclusion"])

    def test_compiled_binder_mode_is_not_lost(self):
        a = "theorem mode (n : Nat) : n = n := by rfl\n"
        b = "theorem mode {n : Nat} : n = n := by rfl\n"
        result = self.compare(a, b, "--theorem", "mode")
        self.assertEqual(result.returncode, 0, result.stderr)
        item = json.loads(result.stdout)["theorems"][0]
        self.assertEqual(item["compiled_changes"], ["binders"])
        self.assertEqual(item["after"]["compiled_type"]["binders"][0]["mode"], "implicit")

    def test_requested_missing_name_is_explicit(self):
        a = "theorem selected : True := by trivial\n"
        b = "-- no theorem here\n"
        result = self.compare(a, b, "--theorem", "selected")
        self.assertEqual(result.returncode, 4, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["selection"], {"name": "selected", "before": True, "after": False})
        self.assertEqual(report["theorems"][0]["changes"], ["removed"])
        self.assertEqual(report["compile"]["after"]["status"], "passed")

    def test_human_output_labels_compilation_and_scope(self):
        result = self.cli(FILE_BEFORE, FILE_AFTER)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("keepAddZero [statement]", result.stdout)
        self.assertIn("proofEdit [proof]", result.stdout)
        self.assertIn("not a proof of logical equivalence", result.stdout)


if __name__ == "__main__":
    unittest.main()
