# Verification record and protocol

## Verification status

- The release solution (`CordicFinal.lean`, SHA-256 `adfda9d139ecb474cc3584fff03e7a863d949d637e21c828afd69b46a7d6592c`) was checked locally using `lake env lean CordicFinalClean.lean` (identical source under its test filename). The local tester reported exit code 0 and no warnings. The complete terminal transcript of this run was not supplied.
- The source contains 44 named axiom audits. To independently record and enforce the permitted axiom sets for this revision, run `python scripts/verify.py`.
- The PDF was compiled with pdfLaTeX and BibTeX; the exact Python experiments passed all 21 comparison rows.
- Independent-kernel checks and statement comparison have not yet been executed. The exact local Mathlib commit was not recorded; this repository pins the official Mathlib v4.36.0 release for reproducibility.

## Verification commands

The authoritative documentation is [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and the [Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).

1. Ordinary compilation: `lake exe cache get`, `lake --wfail build CordicFinal`, `python scripts/verify.py`. The script records `lean-audit.log`; it checks all 44 printed axiom sets and rejects warnings. These checks work on Windows with the Lean toolchain installed.
2. Strict checking: use a fresh nonprivileged Linux machine (a Linux VM is suitable; WSL2 only if its kernel supports the required sandbox). Install `bubblewrap`, use a reviewed Lake configuration and manifest, and ensure no untrusted `.lake` artifacts are reused. Download only trusted official dependency caches if using caches; for highest assurance obtain/build trusted dependencies independently. Run `lake check --paranoid --json` on the solution default target.
3. Statement comparison: in a separate clean workspace, have a reviewer validate `Challenge.lean`, its definitions and the intended mathematical statement independently of the solution. Then run `lake comparator --config=comparator.json --paranoid --json`. `Challenge.lean` intentionally leaves the theorem unproved; its placeholder is not an axiom in the solution and is excluded from ordinary builds. The configuration permits only the three standard axioms. Do not disable the sandbox. The bundled external checkers are invoked by `--paranoid`; successful output is required before claiming their acceptance.

Save the JSON reports, the exact source commit, dependency manifest and toolchain, and the exit codes. Exit code 0 is acceptance; code 1 indicates a failed check and code 2 indicates an environment failure for the strict checking commands. A check may require substantial memory and time. The CI workflows run without repository write permissions and are not a substitute for an independently trusted challenge and checking environment.

## Dependencies

Mathlib release: https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0

Upstream lockfile: https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json

No proof acceptance report is pre-generated or fabricated.
