# ProofDiff

Two Lean files can both compile and still state different theorems. ProofDiff compares the source statements and proof bodies of named theorems, then displays the binders and conclusion obtained from their separately compiled Lean declarations.

## Run locally

Requires Python 3.10 or later and **Lean 4.33.1**. The scanner uses version-specific Lean parser APIs. ProofDiff does not install Lean or any dependencies.

With that version of Lean on PATH:

    python -B proofdiff.py examples/Before.lean examples/After.lean
    python -B proofdiff.py examples/Before.lean examples/After.lean --theorem keepAddZero --json
    python -B -m unittest discover -s tests -v

If Lean is not on PATH, pass --lean with the executable path or set LEAN_BIN to that path. The tests are skipped if no Lean executable is found; a skipped suite is not verification.

In the fixture, keepAddZero's assumption changes from n ≥ 0 to n > 0 while its conclusion stays n + 0 = n. In proofEdit, only the proof source changes; the displayed compiled type does not. The report separates both changes.

## Selecting a theorem inside a namespace

Wrap a declaration in a named block in both input files:

    namespace Demo
    theorem keep (n : Nat) : n = n := by rfl
    end Demo

Use `--theorem Demo.keep`, not `--theorem keep`. Names are matched exactly;
a root-level `keep` is a different declaration. Moving a theorem from
`Demo` to another namespace reports a removal and an addition, not a rename.

## Scope

- The supported subset is standalone plain theorems with a tactic body (:= by), either at the root or in non-nested `namespace A` / `end A` blocks. Names in declarations and block delimiters must be single components: explicit dotted declarations, literal dots in quoted identifiers, and `_root_` are not supported. Nested or dotted namespaces, bare `end`, sections, imports, modified declarations, explicit universe suffixes, attributes, other commands, and unsupported shapes are rejected with a reason.
- ProofDiff takes separate source snapshots, compiles both supported inputs with warnings treated as errors, and only then compares the matched theorems. Compilation failure or unsupported source is not reported as a successful comparison. The selected exact theorem name can also be missing.
- The output combines Lean parser syntax, exact source excerpts, and a readable display of compiled binders and the conclusion. It is **not** a proof of logical equivalence, an API compatibility result, or a proof certificate. Binder renaming or notation changes can affect the comparison.
- Only compile trusted local Lean files. Elaboration runs Lean code; this tool is not a sandbox. It rejects direct proof holes reported by Lean as warnings but does not audit all axioms.

Exit codes: 0 comparison completed; 1 compilation failed; 2 input or tool error; 3 unsupported syntax; 4 requested name missing from at least one input.
