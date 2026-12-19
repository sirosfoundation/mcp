# Predicate families and presentations

[Proof baseline 3ea6295f](https://github.com/sirosfoundation/mcp/commit/3ea6295fffda7871c312881d69eb9e11981ea934) · 19 December 2026 · [branch](https://github.com/sirosfoundation/mcp/tree/codex/family-composition-simplification)

The goal is to qualify a collection of predicate proofs independently of credential authentication. Each installation must tie those proofs to the signed values and justify the access, setup and costs in its own security experiment. Completeness, knowledge, attribution and privacy have separate premises. In particular, evidence of honest behavior alone cannot justify knowledge for malicious submissions.

## Progress

| Package | Deliverable | Status |
|---|---|---|
| U0 | Check compatible interfaces, especially the two credential challenges in the keyed case | Feasible, scoped checks passed |
| U1 | Qualify a family before attachment, test incremental changes and one binding allowance | Joint extension and one binding charge checked |
| U2 | Core contract for public and keyed verification | Checked for single and multi-challenge core readers |
| U3 | Recover one original submission and one successful record. Retain the full observed execution in the honest and privacy results. | Recovery and logged bounds checked for public and keyed cores |
| U4 | Derive applications and audit authentication dependencies | Common family dependency required for all three recovery proofs |
| U5 | Install DATE and polynomial pseudonym on distinct inputs, with overlap and order as separate tests | Three live installations, shared readers, exact keyed report and covered prior simulation checked |
| U6 | Compare the four properties across five operations and record residual obligations | Selected family, installation, equal additive allowances and matrix checked |

Four tmux lanes on 9950-proof use separate Lean outputs and CPU sets. A handles families (14 GiB), B handles credentials and applications (18 GiB), C handles replay and issuer access (18 GiB) and D handles honest observations and privacy (14 GiB). The starting point is the previously checked Lean 4.36.0 baseline. Preflight verified prior source and compiled object hashes. Each milestone records targeted checks against those cached inputs.

The first application milestone covers draft-15 BBS and PS. The second covers the typed, keyed BBS# extension. The oracle scope is one presentation with a shared logical table. The separate independent-setup results remain available. No deployed hash, wire interoperability, time complexity or unrestricted session claim is intended.

## Short reading guide

Start with [the common DATE and pseudonym rule](device-binding/DeviceBinding/DatePmFamily.lean#L47). The family provider proves what the two native readers return when given compatible evidence for the original submission. Each installation must supply that evidence and connect it to the correct signed coordinates. The [dependency check](device-binding/scripts/CheckFamilyDependencies.lean) requires all three recovery proofs to use that same rule.

For new systems in the independent-setup model, start with [Selection.assemble](socket/Socket/Credential/FamilyAssembly.lean) or [Selection.attach](socket/Socket/Credential/FamilySelected.lean) if only knowledge and issuance are needed. For a directly certified joint family, see [Family.substitute](socket/Socket/Credential/MatrixFamilyRecovery.lean). The table below distinguishes these routes from reusing a previous presentation.

## What can be reused

This is a map of sufficient routes. The model and the inputs to each route matter. A design operation selects a final collection of predicates. It does not execute the old and new systems in sequence.

| Guarantee | Initial composition | Add a predicate | Replace the core | Replace a predicate | Remove a predicate |
|---|---|---|---|---|---|
| Completeness | Qualify honest core and family | Reuse the old failure bound with the new conditional failure | Reuse under coverage and an honest replacement | Project a covered old input and prove the new local bound | Project a covered input or qualify the retained selection |
| Knowledge soundness | Align one core and one family | Extend the family reader first | Retain the family game and qualify the new core | Select retained rules and the new rule | Qualify the retained selection |
| Issuance attribution | Match one successful row | Use the enlarged family on that row | Use the new issuer game with the retained family | Check final admissions and the same record | Use the retained reader on the actual issuer prefix |
| Privacy | Simulate the installed view | Charge the new simulation on reachable inputs | Use whole-view coverage or qualify the new core independently | Covered projection plus the new local simulation | Covered projection or direct simulation of the retained selection |

### What each party establishes

* **Family provider.** Specify the predicates, ordered views, supported inputs, local assumptions and eligible classes of provers and readers. Supply a [joint predicate game](socket/Socket/Credential/MatrixFamilyGame.lean) or [derive one from the members](socket/Socket/Credential/MatrixFamilyUnion.lean). A singleton works in the same way. Removing a member from a joint-only guarantee needs an argument about the retained family.
* **Core provider.** Establish authentication of the ordered vector and openings at signed positions, the public or keyed acceptance test, issuer and holder conditions, and any exceptional outcomes. Supply honest and simulation laws only for the properties claimed. An independently installed PS core has no need for the earlier BBS authentication guarantee.
* **Installation.** Check the actual position maps, commitment parameters, admissions, disclosed values and all caller and reader restrictions. Recompute the context and digest when required. For shared logical oracles, account for prior and repeated queries, challenge compatibility, failures, replay cost and the full observation. Equality of a verifier decision alone does not establish equality of its output distribution.

### Choosing a bound

**Independent setup.** [Selection.assemble](socket/Socket/Credential/FamilyAssembly.lean) proves all four properties from the new core and the library entries actually used. This route uses perfect local completeness, public hiding, independent setup, two program-closure obligations and issuance before access to the proof setup. [Selection.attach](socket/Socket/Credential/FamilySelected.lean) instead takes an explicit allowed prefix exposure and requires no privacy or completeness assumptions. Each chosen occurrence contributes its local knowledge error. The total is core error + family error + one binding allowance. Actual attribution adds the final issuer-forger advantage and preserves its call cap. Direct privacy costs the core simulation error plus the selected predicate simulation errors.

[Batch.extend](socket/Socket/Credential/FamilyExtend.lean) can keep the earlier family reader intact and add one native rule. [Attaching once](socket/Socket/Credential/FamilyAttachOnce.lean) avoids charging an earlier comparison again when the final binding client qualifies. [Selection.subset](socket/Socket/Credential/FamilySelection.lean) bounds the retained sum under an injective selection. [Selection.equalAllowances](socket/Socket/Credential/FamilySelected.lean) compares additive prices for matching occurrences. This requires identical nonmember allowances, including the forger price. Reordering actual oracle calls, changing the client or replacing the issuer can change the experiment.

**Earlier whole presentation.** For an addition on existing slots, [addOne](socket/Socket/Credential/MatrixAdd.lean) gives failure at most F + (1 − F)γ and privacy at most ε + σ under its local conditions. Here F and ε are previous bounds and γ and σ are the incoming conditional failure and simulation bounds. [replaceOne and removeOne](socket/Socket/Credential/MatrixChange.lean) require coverage for projecting the earlier honest view. With that coverage removal retains F and ε. [reuseFamily](socket/Socket/Credential/MatrixCore.lean) budgets the change in honest and simulated views for a new core. These are additional ways to reuse evidence. They do not prove that an old whole-presentation knowledge or issuance guarantee alone authenticates a changed installation. New commitment slots require a new layout, core support, hiding and binding accounting.

**Shared tagged logical oracle.** [Blocks](socket/Socket/Credential/FamilyBlocks.lean) aligns actual returns on the same original, [Ordered.presentation](socket/Socket/Credential/FamilyAssurance.lean) composes honest and private block bounds, and the recovery theorems below supply scheme-specific probabilities. The independent-setup selection theorem does not automatically transport these probabilities. The concrete reuse across three cores is the native DATE and PM argument. [BBS and PS privacy](device-binding/DeviceBinding/TriplePrivacy.lean) still have different simulator inputs, including the issuer-linked sample for BBS. [The earlier BBS-to-PS transfer](device-binding/DeviceBinding/TripleSwapTransfer.lean) has its own layout and compatibility assumptions. [Keyed report simulation](device-binding/DeviceBinding/SharpPmPrior.lean) uses a separate public program. No equality of the three full credential formats or of their complete transcript laws is claimed.

## Checked milestones in order

These entries describe what was known at each step. The status table above includes later closures.

### U0 · Separate credential evidence and predicate families at the shared oracle

[SharpBlockReplay.firstTwo](device-binding/DeviceBinding/SharpBlockReplay.lean) consumes the two credential challenges without DATE. The factorization preserves the actual credential return and DATE pair on the existing three-entry submission. The four-entry keyed game was subsequently checked in U5b. [FamilyBlocks](socket/Socket/Credential/FamilyBlocks.lean) separates the readers and applies the same alignment rule to knowledge and a successful-log scan. [FamilyQualification](socket/Socket/Credential/FamilyQualification.lean) extends a library of local contracts before any binding comparison. Extension of a directly qualified joint reader is a separate question. [FamilySchedule](socket/Socket/Credential/FamilySchedule.lean) appends a private block at an admitted prefix, preserving the writes on failure. Its privacy premise concerns the block starting from an individual state. Concrete instantiation must still check that premise.

Delta audit PASS. 4 modules, 56 declarations including 11 internal, 16 named. Only propext, Classical.choice, Quot.sound allowed.

### U1 · Extend a joint family before attachment and separate public and keyed cores

[Batch.extend](socket/Socket/Credential/FamilyExtend.lean) uses the old joint game and one new individual game. [Both projected experiments](socket/Socket/Credential/FamilyProject.lean) retain the original prover tape and the public parameters of the other side. There is no factorization premise on the old reader. [Batch.attachOnce](socket/Socket/Credential/FamilyAttachOnce.lean) gives knowledge and logged recovery at α + ((η + δ) + β), for credential error α, joint family error η, added error δ and one final binding allowance β. Issuance retains the actual forger and its cap. The saved comparison is conditional on the final client qualifying at the stated price. No unconditional projection to a subset is claimed.

[Native](socket/Socket/Credential/FamilyNative.lean) checks a predicate family independently of any credential scheme. [The DATE and PM certificate](device-binding/DeviceBinding/DatePmFamily.lean) uses the two native readers. [SharpBlockCore](device-binding/DeviceBinding/SharpBlockCore.lean) keeps the keyed test with the challenger. [SharpPmSetting](device-binding/DeviceBinding/SharpPmSetting.lean) extends the three-slot oracle setting with an independent PM tag and proves address multiplicity one and exact projection. [Ordered.presentation](socket/Socket/Credential/FamilyAssurance.lean) applies separate honest and privacy block contracts on the actual prefix, including the wallet and verifier tables. The required per-entry support conditions must be established for each application.

Delta audit PASS. 9 modules, 162 declarations including 39 internal, 70 named. Only propext, Classical.choice, Quot.sound allowed.

### U2 · Separate authentication from family evidence in online and keyed installations

[FamilyOnline](socket/Socket/Credential/FamilyOnline.lean) separates issuer authentication, member guarantees and installation wiring in the fresh-signer experiment. [BbsFamilyCore](socket/Socket/Credential/BbsFamilyCore.lean) retains both exceptional outcomes. [DatePmMembers](device-binding/DeviceBinding/DatePmMembers.lean) connects the two per-slot obligations to the same joint readers. [SharpPmFrame](device-binding/DeviceBinding/SharpPmFrame.lean) uses the keyed holder and validity evidence for one credential. It requires the nonzero PM seed policy at the actual signed indices. [FamilyTrial](socket/Socket/Credential/FamilyTrial.lean) retains every original outcome, with expected replay cost at most 1 + d(q + 2m) for m externally appended reads and multiplicity d. This counts complete runs of the second phase.

Delta audit PASS. 5 modules, 58 declarations including 23 internal, 25 named. Only propext, Classical.choice, Quot.sound allowed.

### U3 · Apply a shared DATE and pseudonym certificate to live BBS and PS issuance

[BBS](device-binding/DeviceBinding/BbsFamilyRecovery.lean) and [PS](device-binding/DeviceBinding/PSFamilyRecovery.lean) each prove `qualifiedRecovery` through the same family theorem and [installation rule](socket/Socket/Credential/FamilyOnline.lean). Both use the unfiltered original joint law and a fresh signing draw per forwarded request, with at most s signing calls per derived issuer client. The error is at most 3q₁/|Nonce| + (q₂+3)ℓ/|FieldWord| + onlineScans, with q₂+4 expected complete second-phase runs. Here q₂ includes the prover’s challenge reads. The schemes retain their own reduction terms. In particular, BBS keeps its exceptional branches and PS needs its own authentication argument. This is a reuse of the recovery argument, with no improvement claimed over the existing numerical bounds.

The [multi-challenge bound](socket/Socket/Credential/FamilyTrialBound.lean) charges accepted contact with a previous cell on the original output plus d(q + 2m)ℓ/|Chal| when m readbacks are appended externally. The replay procedure has no keyed scoring input.

Delta audit PASS. 3 modules, 66 declarations including 50 internal, 12 named. Only propext, Classical.choice, Quot.sound allowed.

### U4 · Check direct proof dependencies for both public credentials

[Standalone dependency check](device-binding/scripts/CheckFamilyDependencies.lean) walks the types and proof terms of each quantitative result. Both reach `DatePm.member`, `Blocks.online` and their own credential proof. Neither reaches the earlier combined `sound` or `recovery` theorems. The PS root reaches nine BBS-labelled constants, including the shared field interpretation, slot bound with its generated helpers, and common framing. The script checks this list and excludes BBS authentication. The reverse root has no PS module dependency. This check is tied to the checked versions and their declaration names.

Dependency audit PASS. DeviceBinding.PSDatePm.Config.qualifiedRecovery, 37649 constants and DeviceBinding.BbsDatePm.Config.qualifiedRecovery, 38000 constants.

### U5a · Bind replay to the holder and carry the full issuance prefix

[FamilyPrefix](socket/Socket/Credential/FamilyPrefix.lean) retains the successful log, nonce, original packet and challenge replies on every run. When any occupied address determines at most one nonce across all roles, the charge for all q₁ earlier cells is at most q₁/|Nonce|. [FamilyHolder](socket/Socket/Credential/FamilyHolder.lean) compares the holder and the entire vector before discharging the two domain promises. [SharpPmIssuer](device-binding/DeviceBinding/SharpPmIssuer.lean) and [SharpPmForward](device-binding/DeviceBinding/SharpPmForward.lean) retain the actual keyed signing process and its call cap, including refusals. [SharpPmVerifier](device-binding/DeviceBinding/SharpPmVerifier.lean) checks that the original keyed decision and native PM condition agree with the four-challenge score. The PM and DATE tags remain separate.

Integration correction. The per-member reader equality is named `DatePm.member_readers` so it can be imported with the existing `DatePm.readers`. The two affected recovery checks produced identical object hashes after the rename. Both were imported with the comparison and checked again for cross-credential dependencies.

Delta audit PASS. 6 modules, 88 declarations including 32 internal, 39 named. Only propext, Classical.choice, Quot.sound allowed.

### U5b · Install the same DATE and PM readers with the keyed vector credential

[ThreeFamily](device-binding/DeviceBinding/ThreeFamily.lean) equates the actual native reader outputs when the predicates receive the same inputs. A key-dependent digest must be computed for the particular issuer. [ThreeLayouts](device-binding/DeviceBinding/ThreeLayouts.lean) takes signed DATE position 1 and PM coefficients [2,3] as the principal six-position layout. Separate overlap and permutation tests use [2,1] with DATE at 1, and [1,2] with DATE at 2. All indices are zero-based. Shared coordinates refer to the same commitment and opening.

[SharpPmRecovery](device-binding/DeviceBinding/SharpPmRecovery.lean) proves `qualifiedRecovery` for the typed keyed BBS# extension. Four external reads give q₂+9 expected second-stage runs and a bound of q₁/|Nonce| + (q₂+8)ℓ/|FieldWord| + allowance. The first fee uses cross-role nonce uniqueness. At most s forwarded signing calls include refusals. The PM guard is enforced by issuer admission. [SharpPmBinder](device-binding/DeviceBinding/SharpPmBinder.lean) matches the holder and encoded vector at the first successful row. The reporter exposes its original and replay data to the challenger. Its residual event includes a valid authentication on an unlogged pair, tested local exceptions or conflicting openings. No smallness assumption on this term has been proved. Raw-message injectivity, signature-byte identity and public BBS# verification are outside this result.

[SharpPmHonest](device-binding/DeviceBinding/SharpPmHonest.lean) checks both the key readback and admission on every kept preparation with a valid credential and PM witness. The two rejection checks remain explicit.

Delta audit PASS. 6 modules, 158 declarations including 87 internal, 43 named. Only propext, Classical.choice, Quot.sound allowed.

### U5c · Verify all three dependency paths and compare pseudonym replies on prior tables

[Last.two](device-binding/DeviceBinding/PmLastPrivacy.lean) gives exact equality of the two real PM outputs including the unchanged table on abort, for any prior cache at the same public statement. [Response.two](socket/Socket/Credential/FamilyResponse.lean) keeps the first message and the actual challenge rule. A separate public simulator needs the PM addresses clear. [Dependency audit](device-binding/scripts/CheckFamilyDependencies.lean) now includes the keyed root, with 37,389 reachable declarations. All three applications depend on the same DATE and polynomial pseudonym soundness lemmas. The keyed result uses its own credential reader and successful-holder check.

Delta audit PASS. 3 modules, 52 declarations including 27 internal, 21 named. Only propext, Classical.choice, Quot.sound allowed.

### U5d · Keep the four actual replies and prove equality for matched keyed credentials

[SharpPmDisplay](device-binding/DeviceBinding/SharpPmDisplay.lean) runs the old three lookups followed by the PM step on the same tagged logical cache. Its observation retains even the prefix on a late abort. [Show.equal](device-binding/DeviceBinding/SharpPmViews.lean) gives exact equality for two valid credentials at one issuer, common ordered disclosures and pseudonym, at arbitrary common initial tables. The auxiliary choice of openings proves this equality only. [Show.clear](device-binding/DeviceBinding/SharpPmViews.lean) gives a public simulator with no such choice on fresh scopes. [Show.on_release](device-binding/DeviceBinding/SharpPmReadback.lean) checks that the four entries are present and the actual keyed verifier accepts. [Show.mask_exact](device-binding/DeviceBinding/SharpPmGuard.lean) prices the uniform PM mask rejection at exactly one inverse field order.

Delta audit PASS. 5 modules, 101 declarations including 75 internal, 21 named. Only propext, Classical.choice, Quot.sound allowed.

### U5e · Prove the scored release probability and public simulation for the keyed family

[SharpPmSupport](device-binding/DeviceBinding/SharpPmSupport.lean) preserves every earlier answer. The first rejection has no writes and the final one preserves the three preceding lookups. [SharpPmReport](device-binding/DeviceBinding/SharpPmReport.lean) includes the keyed decision, packet, front, pseudonym and full table. For a valid held credential with N commitments, acceptance is (1 − 1/r)^(N+2) at every prior table, for scalar field order r. This excludes acquisition of that credential. The two-real equality holds at any common prior. Exact public simulation is proved for clear scopes, including empty tables. The public simulator needs the disclosed vector and pseudonym but no keyed check.

Delta audit PASS. 3 modules, 79 declarations including 59 internal, 13 named. Only propext, Classical.choice, Quot.sound allowed.

### U5f1 · Compare three live signing experiments for the same six credential attributes

[Three.shared_vector](device-binding/DeviceBinding/ThreeLive.lean) supplies a common message vector with a DATE value of 7 and two distinct nonzero polynomial coefficients. Each scheme has its own signing and showing experiment. The ordinary BBS failure bound is 2⁻²⁵⁰, PS at most 1/r, and keyed success exactly (1 − 1/r)⁶. These are honest correctness results under the typed setup hypotheses. The hash inputs, issuer laws and observations may differ.

[Show.one_exact](device-binding/DeviceBinding/SharpPmOne.lean) gives (1 − 1/r)^(N+3) for the actual keyed signing draw and the four reads, including a refusal and a late stop in the experiment. A successful record contains the original input, issuer and domain. [ThreeInputs](device-binding/DeviceBinding/ThreeInputs.lean) shows existence of an eligible holder for the same vector, with no assumption that all holder choices are valid.

Delta audit PASS. 3 modules, 50 declarations including 27 internal, 11 named. Only propext, Classical.choice, Quot.sound allowed.

### U5g · Compose public simulation attempts across a prefix and one cached lookup

[Screen.chain](socket/Socket/Credential/FamilyPaid.lean) multiplies the success factors of exact partial simulators. Only reachable real inputs need a valid suffix law. [Last.attempt_law](device-binding/DeviceBinding/PmLastPrior.lean) instantiates the public choice for the PM reply at price 1/(b+1) where b counts possible earlier replies from a supplied set. [FamilyRetry](device-binding/DeviceBinding/FamilyRetry.lean) separates simulator timeout from an actual participant abort.

Delta audit PASS. 5 modules, 58 declarations including 26 internal, 24 named. Only propext, Classical.choice, Quot.sound allowed.

### U5h · Simulate the complete keyed report with bounded retries on covered prior tables

[Show.prior_cost](device-binding/DeviceBinding/SharpPmPrior.lean) handles occupied cells for one keyed presentation. Supply public sets containing all cached reply values in the two parts of the table. With b and a distinct values in those sets, the simulator needs (b+1)³(a+1) attempts in expectation. At t attempts the exact distance to the real report embedded as a successful simulation equals the timeout probability (1 − 1/((b+1)³(a+1)))^t. A real failure is a retained report. An outer timeout is separate. This does not bound work within each attempt. Empty tables with empty covering sets give a successful simulation on the first attempt.

Delta audit PASS. 3 modules, 86 declarations including 74 internal, 9 named. Only propext, Classical.choice, Quot.sound allowed.

### U6 · Select qualifying family members and consolidate the four-property reuse matrix

[Selection.assemble](socket/Socket/Credential/FamilyAssembly.lean) needs local laws only for rules in the image of the final selector. [Selection.attach](socket/Socket/Credential/FamilySelected.lean) derives knowledge and issuance from a single selected family with separate closure checks. Omission, repeated use, permutation and replacement can all be expressed by selections. This is a result about the final design under the specified hypotheses.

Delta audit PASS. 3 modules, 37 declarations including 26 internal, 11 named. Only propext, Classical.choice, Quot.sound allowed.

### U6b · Route all three recovery results through one predicate family theorem

[DatePm.qualified](device-binding/DeviceBinding/DatePmFamily.lean#L47) now supplies both the individual member and joint reader paths. [CheckFamilyDependencies](device-binding/scripts/CheckFamilyDependencies.lean) requires that theorem from all three quantitative roots. The family theorem has 24,154 reachable constants. The final PS, BBS and BBS# walks reach 37,650, 38,001 and 37,394 respectively. They exclude the other schemes’ named credential proofs. The keyed path shares generic linear algebra with PS. The five direct importers of the reorganized modules produced byte-identical Lean objects.

Delta audit PASS. 2 modules, 19 declarations including 1 internal, 18 named. Only propext, Classical.choice, Quot.sound allowed.
