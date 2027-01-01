# Replay coverage and diagnostics

## Supported procedure

Use `./verify.sh full` with the pinned dependencies. The command checks the module inventory before replay and exits unsuccessfully if any stage fails. It compiles the audit modules separately from the scientific library.

* [The replay script](../Audit/replay.sh) starts one invocation of the pinned Lean kernel checker per library submodule (453) and audit module (33). It requires exactly one named replay in each log. The 486 process logs are in `.lake/review/replay/`.
* `leanchecker --fresh -v CredProofs` replays the library and imports into a fresh environment. The default root is exactly six imports with no local declarations. The [scope check](../Audit/scope.py) insists that all library modules are reachable. The full command saves the log as `.lake/review/integrated.log`.
* `leanchecker --fresh -v Audit.Release` replays the library and all audit imports together. The [coverage check](../Audit/coverage.py) compares that closure to the actual 487 source paths. The combined root is checked for an empty local declaration set in a subsequent import. Its fresh replay log is `.lake/review/combined.log`.

These runs use the standard Lean kernel. They do not constitute an independent implementation of that kernel. The other scripts also check the source inventory, forbidden assumptions and transitive logical dependencies.

## Extra bare-prefix diagnostic from the baseline

The two failed P0 diagnostic receipts remain in [Checks.tsv](Checks.tsv) under `ScopeReplay` and `ScopeWhole`. On Linux x86-64, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), the extra non-fresh command `leanchecker -v CredProofs` again terminated by SIGSEGV (139). This occurred even with one worker, a 64 MiB allowed stack and a 32 GiB memory cap. The same outcomes can be inspected in [the preflight summary](Preflight.tsv). A zero diagnostic wrapper exit records successful data collection, including failures of its child processes.

| Additional diagnostic | Observation |
| --- | --- |
| Two separate commands on `CredProofs.Foundations.Law` and `CredProofs.Foundations.Service` | Both passed |
| The same two names passed in one invocation | Exit 139 |
| Each of `Lean.CoreM` and `Lean.Replay` alone | Both passed |
| Both Lean modules in one invocation | Exit 139 |
| Each of `Mathlib.Data.Nat.Size` and `Mathlib.Data.Int.Basic` alone | Both passed |
| Both Mathlib modules in one invocation | Exit 139 |
| `Lean.Util.Path` with `Lean.Data.Name` | Passed |

One debugger sample of the failing project prefix showed `lean_name_eq` called from `l_Lean_findOLean` inside `l_replayFromImports`, during module lookup. Peak memory in that debugger test was 600,186,880 bytes. There was no reported kernel rejection or memory-limit termination. This evidence localizes a failure in a multi-target checker process. It does not identify a definitive root cause or rule out every resource effect.

In the installed `LeanChecker.lean`, ordinary mode expands a name as a prefix and schedules one task per matching module. The fresh mode takes one exact root and replays its imported environment. The extra prefix diagnostic is excluded from the success criterion and documented here. All first-party declarations remain subject to the supported checks. No replacement checker or patched toolchain is used.

## Historical preflight bookkeeping

The first interface test stopped at an incorrect expected count in the new correspondence checker, after the library and both dependency scans passed. There are 18 numbered rows and **nine** additional rows. The checker now requires the exact set of nine names, all numbered labels and their supporting declarations. The earlier failed test is retained as `I5quick`. No change to a theorem or proof was required.
