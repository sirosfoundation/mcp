# Paper A · single-wallet edition

This standalone Lean 4.36.0 project contains the proofs for composition,
reuse and the retained credential applications. The public CR-10 release
remains the historical reference. No file from another edition is needed to
build this tree. The scoped edition omits the interleaved multi-user game,
adaptive holder corruption, and the reductions and controllers for that game.

**Start with [the results and manuscript crosswalk](Evidence/PaperA.md).**
[Named statements](Evidence/Headlines.tsv) · [Proof map](Evidence/Proofs.tsv) ·
[30 CR-10 entries](Evidence/CR10Links.tsv) · [20 reuse cases](Evidence/AdditionMatrix.tsv) ·
[All manuscript links](Evidence/PaperLinks.tsv) · [Run record](Evidence/Checks.tsv)

## Verify this edition

Use a Linux checkout with Git, Elan, Bash, Python 3 and GNU command-line tools.
Use the Lean version in `lean-toolchain` and the package revisions in
`lake-manifest.json`. Lake may fetch dependencies on the first run.
The optional Mathlib cache command needs network access.

```sh
lake exe cache get             # optional
bash Audit/check.sh            # includes lake build CredProofs
bash Audit/Sanity/run.sh       # statement examples, hypothesis probes and finite checks
REPLAY_JOBS=7 bash Audit/replay.sh
```

The last command checks each of 411 submodules and then runs
`leanchecker --fresh -v CredProofs` over the entire import closure.
Leave the default four jobs, or reduce the number, on smaller machines.
See [replay details and a checker diagnostic](Evidence/PaperA.md#kernel-replay).
Machine-readable output goes under `.lake/review`.

## Read the proofs

| Question | Entry point |
| --- | --- |
| What does the verifier accept and what must a reader return? | [Statements](CredProofs/Statements.lean) and [composition](CredProofs/Results/IV.lean) |
| What can be reused after a change? | [Case theorem](CredProofs/Theory/Reuse/Matrix.lean) and [per-case evidence](Evidence/AdditionMatrix.tsv) |
| How can a predicate be added on existing openings? | [S1–S12](CredProofs/Paper/Generic/Addition.lean), [request scope](CredProofs/Paper/Generic/RequestScope.lean) and [logged recovery](CredProofs/Paper/Generic/LoggedRecovery.lean) |
| Which calls, retries and tables are retained? | [Shared oracle](CredProofs/Results/V.lean) and [held-credential privacy](CredProofs/Applied/HeldReuse.lean) |
| What do the three credential experiments share? | [Concrete imports](CredProofs/Results/Concrete.lean), [native family](CredProofs/Security/Predicates/Family.lean) and [dependency checks](Audit/Reuse.lean) |

Reuse concerns a security argument. The holder makes a fresh presentation
for each verifier nonce. The optional shared-oracle extension for an added
pseudonym has its own build and is outside this tree.
