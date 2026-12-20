# From the research questions to Lean

These section labels refer to manuscript snapshot `a2f5264`. The module names follow the subject so that a later change in section order need only change the reading guide. The [full index](Evidence/Claims.tsv) preserves the snapshot's original labels.

## Composition

**When can separately developed systems be combined?** Start with [the family game](Lib/Socket/Credential/MatrixFamilyGame.lean#L36). The predicate reader must refer to the committed values indicated by the public request. A credential reader must link the openings to a single authenticated vector. The composition compares their answers on the original submission. Inspect [the final assembly](Lib/Socket/Credential/FamilyAssembly.lean#L35) for the actual quantifiers.

| Paper | Read first | Question to check |
|---|---|---|
| I–III | [Overview](README.md) and [input types](Lib/Socket/Credential/TypedStatements.lean) | Which coordinates are disclosed, which are committed, and in what order does each predicate use them? |
| IV | [Contracts](Paper/Contracts.lean) | Does the family qualify directly or via its members? What programs are admitted? |
| V | [Composition](Paper/Composition.lean) | Which premises are used for each honest bound, recovery and attribution? |
| VI.A | [Independent setup](Paper/Models/Independent.lean) | Do the local challenges have the required joint laws? Can each projected prover and reader be used? |
| VI.B–D | [Ordered observations](Paper/Models/OrderedOracle.lean), [replay](Paper/Models/Replay.lean), [histories](Paper/Models/Adaptive.lean) | Which earlier calls, replies, observable failures, and charges must be retained? |
| VII | [Core](Paper/Reuse/Core.lean), [predicates](Paper/Reuse/Predicates.lean), [limits](Paper/Reuse/Limits.lean) | Are the earlier inputs covered and the changed programs eligible? |
| VIII.A and supplement | [Device checks](Paper/Applications/Device.lean) | Do the native checks use matching public inputs? What remains visible on failure? |
| VIII.B–D | [Three readers](Paper/Applications/ThreeCores.lean), [held privacy](Paper/Applications/HeldPrivacy.lean), [issuer games](Paper/Applications/Attribution.lean) | Which result is shared and which costs depend on the credential? |
| IX and appendices | [Evidence](Evidence/README.md) | Which claims are represented in Lean, and how are the dependencies checked? |

A joint family certificate is a possible input to the family recovery argument. [Selection.assemble](Lib/Socket/Credential/FamilyAssembly.lean#L35) takes the particular route through selected members and their separate laws. It does not derive all properties from one joint reader certificate. Inspect the typed coverage, support and simulation premises in the linked theorems before using the paper's more abstract rules.

## Reuse for one fresh presentation

**Which arguments survive a change?** Each column below links to one theorem for independent setup. Follow [the formal index](Paper/Reuse/Matrix.lean) or read the [20 conditions and allowances](Evidence/Matrix.tsv). Entries in *italics* can use a bound for the old whole presentation. The other change entries require a qualifying argument for the retained family or system. The first column constructs the initial guarantee.

| Property | [Compose](Lib/Socket/Credential/FamilyAssembly.lean#L35) | [Add](Lib/Socket/Credential/MatrixAdd.lean#L21) | [Replace core](Lib/Socket/Credential/MatrixCore.lean#L24) | [Replace predicate](Lib/Socket/Credential/MatrixChange.lean#L23) | [Remove](Lib/Socket/Credential/MatrixChange.lean#L51) |
|---|---|---|---|---|---|
| Completeness | Perfect under the displayed laws | *F + (1 − F)g* | *F + c + m* | *F + (1 − F)g* | *F* |
| Knowledge | a + Σe + b | t + e + b | a + h + b | t + e + b | t |
| Issuance attribution | a + Σe + b + u | t + e + b + u | a + h + b + u | t + e + b + u | t + u |
| Privacy | d + Σp | *P + p* | *d + m + P + v* | *P + p* | *P* |

The letters abbreviate hypotheses or costs of the **indicated experiment**. Equal letters across columns do not imply equal numerical advantages.

- **F** and **P** are old honest failure and simulation bounds. **g** prices the new predicate's failure on retained successes. **c** and **d** price the current core's failure and simulation. **m** and **v** bound changes in real retained observations and simulated commitment outputs under the core theorem's coverage premise.
- **a** and **h** are core and family knowledge errors. **e** and **p** are local knowledge and simulation errors. Sums count selected occurrences. **t** is a guarantee for the retained system, which can already include costs. **b** is a final eligible commitment comparison. **u** is the advantage of the resulting issuer client. The signing cap is separate.
- The edit theorems use existing slots. New slots, a different context, or a new observer can change the experiment. Replacement and removal require appropriate coverage even for projecting honest bounds. If coverage fails, direct composition may still apply.
- One comparison suffices when an extended predicate family is attached once under the [batch theorem](Paper/Reuse/Predicates.lean). Earlier costs already absorbed in **t** do not disappear. No arbitrary subset guarantee follows from joint qualification. Preserving an occurrence sum does not imply execution-order independence.

### Worked reading path for a core change

1. Open [the unchanged family game](Paper/Contracts.lean). Hold its public input domain and permitted programs fixed.
2. Read [the replacement theorem](Lib/Socket/Credential/MatrixCore.lean#L24). Check the new authentication guarantee, the two distinct closure premises, the binding client and the signing cap. The changed credential provider supplies its own authentication proof.
3. For the honest rows inspect [coverage for privacy](Lib/Socket/Credential/TypedPrivacyReuse.lean#L73) and [coverage for completeness](Lib/Socket/Credential/TypedCompletenessTransfer.lean#L118). Each eligible new witness needs an appropriate old counterpart at the same request.
4. Read [the boundary cases](Paper/Reuse/Limits.lean). The example with a defective checker is different from a sound date-range proof. A change to issuer admission alone does not turn a sound range check into a false one.
5. For a focused dependency test after building, run `lake env lean Audit/Frozen/CheckFamilyDependencies.lean`. This checks native reader reuse in the concrete examples. It does not carry the independent-setup table into the shared oracle.

## What is shared in the three applications

[DatePm.qualified](Paper/Applications/ThreeCores.lean) relates compatible evidence to the native DATE and polynomial pseudonym reader conclusions. Each credential supplies compatibility for its own original submission and links the selected openings to its own signed positions. The [separate-seed layout](Lib/DeviceBinding/DatePmSeparateBoth.lean#L32) and the overlap regression have different coordinate assumptions.

| Credential | Recovery | After prior honest presentations | Additional obligations |
|---|---|---|---|
| BBS | [BBS reader](Lib/DeviceBinding/BbsFamilyRecovery.lean#L71) | [Extra request](Lib/DeviceBinding/BbsAfterExtra.lean#L82) or [saved sample](Lib/DeviceBinding/BbsAfterShows.lean#L82) | Preserve exceptional alternatives. The extra-request case allows s + 1 signing calls. The saved-sample case needs the stated supplier and allows s. Keep the one-time sample cost distinct from prior contact. |
| PS | [PS reader](Lib/DeviceBinding/PSFamilyRecovery.lean#L66) | [PS experiment](Lib/DeviceBinding/PSShowClaims.lean#L83) | PS supplies its own issuance, replay and authentication argument. The derived signing client uses at most s calls. |
| Typed keyed BBS# | [Keyed reader](Lib/DeviceBinding/SharpPmRecovery.lean#L66) | [One-pass application](Lib/DeviceBinding/SharpMergeSix.lean#L36) | Both credential challenges are needed. Match holder and vector in the same record. The s-call bound applies to the [revised reporter](Lib/DeviceBinding/SharpMergeAllowance.lean#L44). |

In the after-show experiments, an honest-only row confers no entitlement. Check the actual freshness rule and the retained original law. A bound on missed recovery covers the indicated fresh unsupported acceptance by inclusion. Expected replay counts and oracle calls are separate resources. Reducing a simulation term need not improve the total when the provider client changes.

### Two distinct PS privacy routes

| Input | Direct PS comparison | Transfer from BBS for a held credential |
|---|---|---|
| DATE | [One presentation](Lib/DeviceBinding/DatePsObserved.lean#L63) | [Finite history](Lib/DeviceBinding/DateHeldFinite.lean#L94) |
| DATE and polynomial pseudonym | [One presentation](Lib/DeviceBinding/TriplePrivacy.lean#L83) | [Finite history](Lib/DeviceBinding/TripleHeldFinite.lean#L85) |

The right column uses the earlier BBS privacy argument and the replacement comparison. [The held dependency test](Audit/Frozen/CheckHeldDependencies.lean) excludes twelve direct PS whole-privacy shortcuts. The auxiliary BBS sample stays on the proof side. One credential is held across calls. The public case stays fixed as required by the theorem. Covers must be available before fresh preparations and cover the relevant digests. The price is averaged over the real history. Preserve the replies, stops and snapshots specified by each experiment. An observer with access to replies does not thereby receive the whole private table.
