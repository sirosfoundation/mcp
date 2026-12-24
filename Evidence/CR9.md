# CR-9 · Honest coverage and knowledge soundness

Paper `7389141eefb5542734408deb66890bb81534f6a2` · §VI.D, replacement.tex 302–311 · E11 · local tag `release-7389141`

## What this example establishes

[The proposition](../CredProofs/Paper/Generic/Limits.lean#L98) and [the theorem](../CredProofs/Theory/Reuse/Separation.lean#L190) use the actual one-slot installation and reader games. The [example](../CredProofs/Model/Examples.lean#L156) has a public setup bit `u` and a commitment `u XOR b`. This is perfectly binding. Anyone can recover the bit. There is no assumption of commitment hiding.

The predicate requires one. Its defective verifier accepts every present proof. The old core forces one, so the old joint game has perfect knowledge. The replacement core authenticates the bit equal to the verification key. Every valid new input therefore has key one and has an old counterpart with the same request, signed vector, auxiliary data and honest view. Both honest games are inhabited for either context and have zero completeness and simulation error. The new core also has zero local knowledge error.

[One writer](../CredProofs/Model/Examples.lean#L236), chosen before setup, commits to zero using the public setup and submits under key zero. At **every** setup the verifier accepts and the joint relation has no witness. Each randomized reader misses with probability one on this submission. Thus the new installation fails knowledge for every error allowance below one. This shows why coverage of honest inputs alone cannot carry the old knowledge bound across replacement. The example says nothing adverse about a sound DATE proof. The [earlier two-bit test](../CredProofs/Theory/Reuse/Masked.lean#L31) remains separately registered.

## Review and preservation

* Parent `55036246e6fb46c6ceae88dbda29eef7e2fa4b1f`. The reviewed changes are 15 example declarations and one closed proposition. The [initial manifest](Statements-CR9.sha256) was committed at `f84a230dcbcf682778919c96e13880edc143bbcc` before the proof.
* The approved annotation patch changed documentation in the two source files. The [release manifest](Statements-CR9-release.sha256) retains all 2,646 kernel type and body pairs, including all 2,630 from CR-8. Both full declaration dumps compare byte for byte. The audit checks both manifests and recomputes the current dump.
* [Paper links](ProofLinks.tsv) L077 and L330 point to the same full theorem. All 396 printed macros retain their arguments. L058–L078 move down two lines each, counting the opening line of L058. [Label spans](LabelDelta-7389141.tsv) and proof links are separate counts. No label was added or removed. The 17 headline aliases, all 20 matrix cases and all 40 Section VII results remain in place.

| Item | SHA-256 |
|---|---|
| Reviewed addition | `d4bbb0518c2bc972acbc3a75a99d8dc57832ec3884f2dc6b8ddd6b8388145eb1` |
| Approved annotations | `66c4a7cc7242fa89c0db63f4966d129e67b839075ee2739d6d5f438c15c1a084` |
| Initial manifest | `c840ffc53480e015268e93cb9822bbf28236a42cdc160a9ab95eac67684bdaab` |
| Release manifest | `b8396fb85e808328b04ad7975d68ca942c568345eb4fe6dcb5744ea6f2a42988` |
| Each kernel dump | `e0d35073c46c03b6e0db3859ca7da309fbd533480befc5cb2a9d0c8b10569a54` |

## Checks

[Run receipts](CR9Checks.tsv) record exit codes, resource usage and log digests. [Build inputs](CR9Inputs.sha256) identify the exact 485 files checked at build and replay. External packages came from the pinned cache.

| Runs | Finding |
|---|---|
| R1178–R1182 | Verified the reviewed statement, the proof and both dumps. Two proof drafts failed during Boolean rewriting and support elimination. R1181 corrected both. |
| R1183 | A clean first-party build completed 7,741 jobs in 75 seconds. |
| R1184, R1187, R1191 | All three fresh roots and all 480 distinct modules under the project directory passed kernel replay. The first per-module driver R1185 exited 1 without module output or a diagnosis. R1187 used an explicit sorted list. R1191 compared the successes against the source list and rechecked the inputs. |
| R1188–R1189 | The first positive exercise did not unpack a conjunction. The corrected test checks acceptance and absence of witnesses independently for each setup bit. All 27 test modules and 25 finite checks passed. |
| R1186, R1190–R1191 | Full audit of 111 registered statements and 17 headline aliases. The dependency table retains 3,069 records. The concrete import closure has 479 modules and 9,061 emissions for 8,845 names. The remaining module is the statement aggregator, checked separately. Among 93 repeated names, only the module list for `Challenge.run.eq_1` grew. All 1,318 core inventory rows are unchanged. |

[The dedicated check](../Audit/separation.py) confirms the key proof-body dependencies and a 221-declaration closure with no dependency on the earlier regression or a concrete application. It verifies the source destinations for 268 linked names, 775 proof ports and 290 definition origins. These checks complement the kernel replay. The mapping from a paper claim to a formal statement still requires reading both.

```sh
lake env lean Audit/Inventory.lean > .lake/cr9-owners.tsv
python3 Audit/inventory.py .lake/cr9-owners.tsv
python3 Audit/separation.py .lake/cr9-owners.tsv
python3 Audit/anonymity.py
```
