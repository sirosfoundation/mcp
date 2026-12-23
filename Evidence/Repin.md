# Change register for 20a2cb0

The [label comparison](LabelDelta.tsv) is between 520852fb and 20a2cb0. It records exact surrounding spans including comments. Nested spans overlap. The new manuscript has 99 labels on 98 source lines including 96 labels in active inputs. Of the 78 in scope, 47 spans changed and 31 were identical. Across all labels 58 changed, 37 matched, four proof headings appeared and the old public-core heading disappeared. X02 remains a deferred application boundary in the opening of VII and the evidence appendix.

## Mathematical scope

* [Named environments](Environments.tsv) cover 17 statements. Seven changed textually. Only the two conditional failure premises of th:complete require a change in a mathematical definition. The three other IV theorems, th:multiuser, prop:bit and prop:flag retain the registered arguments. The proof of IV.A must bound three disjoint first failures. The stronger pointwise hypotheses suffice by averaging on the two prefixes. They remain useful for the honest installation.
* [Claims](Claims.tsv) and [targets](Targets.tsv) include the new Appendix A proofs of 14 results. The visible bit and hidden flag examples retain their arguments in VI.D. The proof of the interleaved comparison is in the recovery appendix. The 20 [matrix entries](Matrix.tsv) are selections of one indexed proposition.
* V.B retains decision agreement at a fixed oracle and the separate tree requirement. G05 is resolved at shared-oracle.tex lines 114–116 because the reply itself counts. The singleton test C17 remains. V.D retains the auxiliary issuer charge and the call accounting. VI.A retains the member-wise selection premise and the restriction on adversarial coverage. The refusal example in VI.D remains at replacement.tex lines 279–283.
* VII.A still distinguishes fixed inputs from held-credential histories. VII.B retains all four rows with the same caps and charged errors. VII.C names the keyed verification requirement, including resubmissions. The keyed non-vacuity link is in annexes/recovery.tex lines 329–330. A table row stated under its realization conditions still needs those conditions proved. See [provider obligations](Obligations.tsv).
* Appendix letters B through F now identify composition, cores, recovery, privacy and evidence. Internal names stay stable. CR-1 keeps the member parameter as the single challenge. The old guide description has been corrected accordingly.

## Strict comparison with the previous edition

| Comparison | Renamed modules | Raw type differences | Raw value differences | Type differences after prefix map | Value differences after prefix map |
|---|---:|---:|---:|---:|---:|
| Rename only | 4 | 7 | 12 | 0 | 0 |
| New statements | 4 | 7 | 13 | 0 | 1 |

All 2,631 names agree. Module attribution changed for 37 declarations. In 62 places a generated binder contains the module path before its unchanged numeric identifier and hygiene suffix. The comparison replaced only that exact path. AppendixA to Bridge accounted for 17 occurrences, AppendixB to Cores for zero, AppendixC to Recovery for 43, and AppendixD to Privacy for two. The rename-only control then matched every serialized type and body. After all changes the only differing value was CredProofs.Model.Honest.requirements. No binder or metadata was erased. The usual [manifest check](../Audit/freeze.py) does no rewriting.

The raw comparison detected generated identifier changes. An initial diagnostic also failed when it looked up the earlier paths in the new tree. Repeating the comparison in each source root reproduced the measured differences. The docstring check now verifies explicit appendix sources as well as section symbols. Each of the 209 affected declarations had its corresponding section anchor in the previous source, and the checker enforces the counts 47, 61, 83 and 18 for B through E. R672 recorded the old example against the changed hypotheses and R673 the adapted example.

## Approved diffs

| Request | SHA-256 |
|---|---|
| CR-4 source commentary | 92655a52708e74a51d68c6d528e411a2106e0d533840e9e1dc8042f6cdd5e2e0 |
| CR-5 event-conditional completeness | 971b6a79abdcd5ffc67f0d4ebbcd0658396c47aff55501e30a11752c36aef571 |
| CR-6 content-based module paths | 849e1bd3336ad51c9053a344b20d8b86cc599f18c82414ad495b07e31f0e0ceb |
