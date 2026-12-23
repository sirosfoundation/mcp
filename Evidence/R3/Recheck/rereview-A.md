# Re-review A: Sections II–VI and Appendices A, C, D (revised closure)

Scope: F1, F2, F3, F4, F11, F12, F13 (Generic parts), F14 (except the VII.B and App. B parts), F16 and F17, plus the `th:replay` ℓ convention and the ported multi-round tree bound. I reviewed by reading only. Nothing was built.

## Summary of what is still open (most serious first)

1. **`Layout.eligible` (Concrete/AppendixB.lean:33-49), App. C.A: tautological. FORMALIZATION-WRONG (low–medium).** This is the F14 item "App C.A beyond its truth table", and it repeats the F13 pattern.
   - Every conclusion follows from the hypotheses plus the `meets` truth table that `Layout.intervals` already states.
   - The hypotheses assume the two substantive claims outright:
     - "a fresh honest presentation exists for every meeting record": l. 42-45;
     - "a recovered range witness excludes a non-meeting record": l. 46, `explains x l u z → meets x.2 l u`.
   - `prep`, `present`, `ok`, `explains` and `ready` are all arbitrary. Nothing ties them to the BBS# installation that the paper's `SharpEligibilityShows/Excluded` links point to.
   - Three hypotheses are never used: l. 39 (same disclosed values) and l. 41 (`x.2 3 ≤ 3`).
   - Fix: instantiate it at the keyed BBS# installation's preparation, DATE prover and range-witness reader, or drop it and keep only `intervals`.
2. **F3, budget scales: the IV-E edits ignore `prior` (Edits.lean:100-108, 115-127). CHANGED-APPROACH-OK, residual inertness.**
   - `prior ≤ final` is the only place `prior` appears. Every class and bound is read at `final`, and `Scale.grows` enters no hypothesis or conclusion.
   - Each statement is therefore equivalent to its `final` instance. That is sound and matches "recheck … at the extended budget". It still does not link the edit to the original theorem's budget.
   - Not wrong, but the "budget at least the original one" carries no content.
3. **F16 (`Examples.fair`, Model/Examples.lean:10): unverifiable here.** The bundle contains no Sanity file.
   - The definition is consistent with the closure's own convention: `Honest.word = uniformFin (2^192·2^192−1)` reads `uniformFin n : Fin (n+1)`.
   - `Ex.retry`, `Ex.visibleFailure` and `Prop.bit/flag` still depend on it. PARTIAL until the proof of `Pr[fair=true]=1/2` is shown.
4. **F17, registers: unverifiable.** `declarations.tsv` and `Statements.tsv` are not in the bundle. The `Recovery.entries` doc comment is fixed (Concrete/Attribution.lean:36). PARTIAL.
5. **F4: `EditRule.instantiate` ties the abstract `Edit` to an ad hoc extended experiment (Edits.lean:47-55; Model/Attachment.lean:44-59). Minor.**
   - The extended experiment is `Attachment.display/simulate`, not the real view of an `Installation` over the extended family.
   - It is faithful to the paper's $X_+$, but it is a separate definition. Acceptable.

Everything else in scope is FIXED or MATCHES.

## Item verdicts

| Item | Verdict | Lean | Reason |
|---|---|---|---|
| F1 | FIXED | Composition.lean:69; Members.lean:101; Model/Independent.lean:109 | `Th.directPrivacy` and `Lem.memberDirect` now conclude `s.honestSetup b`, i.e. the simulator's setup has u-marginal `c.setup`. This is the paper's "𝒮 sampling u honestly" (secure-composition.tex:216-217). The witness `dummy` satisfies it by construction, so the hypotheses still suffice. The quantifier order is unchanged: one b, then ∀ eligible (k,x,w) inside `Accurate`. |
| F2 | FIXED | Model/Early.lean:86-90; Members.lean:24-31; Edits.lean:87,119; Members.lean:81; AppendixA.lean:146 | `Early.unsupported` is now `Accept ∧ ¬∃ row ∈ encode<$>log, Installation.explains …` (= `Def.explains`). The key is `g.key ι`, the parameter is u, and the statement and C are those of the submitted packet. This is exactly eq:issuance's `∄ℓ∈𝓛 Explains`. `Lem.vectorExplains` states the equivalence with vector-log recovery under `publicVectors`, and it is provable from `matchRecord i (encode m) v sig ↔ v=m`. `publicVectors` is now in `changeIssuance`, `extendIssuance`, `memberIssue` and `bridgeIssue`. `publicVectors` gained "registered at supported issuers" (Contracts.lean:41). That is unused by the inequalities and is a harmless reading of "publicly verifiable". |
| F3 | CHANGED-APPROACH-OK (see open item 2) | Model/Admission.lean:45-64; Composition.lean:20-58; Edits.lean:97-127 | Classes, programs and access predicates are now monotone `Scale`s, and bounds are `Nat → Cost`. All named results read everything at one `budget`, which is the paper's "uniformly over the declared class at its budget". The edits are stated at `final ≥ prior`. Core and binding are rechecked at `final`. The retained-family bound enters via `parts.qualifies (bs.get final).family`, whose local rules are existential, so an earlier family qualification can be reused if the projections stay inside it. That matches secure-composition.tex:286-295. `prior` and `grows` are inert. |
| F4 | FIXED (minor note, open item 5) | Edits.lean:37-43, 47-55; Model/Attachment.lean | `attachPrivacy` now has `admitSim (rebuild ∘ drop)` (paper l. 331) and concludes an admissible map exists. The witness is trivial; the content is the ε+δ bound, which is proved via the K-coupling (I checked it: wired + accurate + covered + data processing). `instantiate` shows that a concrete `Attachment` on an eligible input with `p.valid` yields `restriction`, `wired`, `extended =ᵈ display` and `simulate =ᵈ simulated>>=rebuild`. I checked each conjunct by unfolding `edit`/`added`: the retain/draw reordering, `question`'s B = C∘slots = Com(m∘J∘S, ρ∘S), the definitional appendSim, and the check equality. |
| F11 | FIXED | AppendixC.lean:77-87; Model/Interleaved.lean:68-75 | `supplementRun` now models the composite: draw M*, real `issue`, `(1,[],none)` on refusal, otherwise `execute` with `make m a` and counter/log prefixed. The statement bounds `z.1 ≤ s+c+1` and pins down both branches (halt ⇒ exactly one call, empty log; success ⇒ calls+1 and `m :: entitled`). This matches shared-oracle.tex:352-356. "Policy-admitted" is the `admitted` premise. |
| F12 | FIXED | Limits.lean:45-68; Model/Examples.lean:121-146 | `Ex.visibleFailure` now builds the actual `Attachment` (`second b` on slot 0 returning public `b`, or refusing on a fair setup bit). It states `Prop.bit` (retained standalone error ≥ 1/2, exact old privacy), `covered`, `wired`, `accurate 0`, the reconstruction identity, distance(display, simulate) = 0 and refusal mass 1/2. These are the §IV-E premises and conclusion. `Ex.honestOnly` now adds `(maskedGame false).Knowledge unrestricted 0 ∧ ¬(maskedGame true).Knowledge unrestricted 0`. I checked both: old accepts force b=1 and witness `true` is always valid; new writer `(0,0)` is accepted with no valid witness. This is a genuine separation against `Challenge.Knowledge`. |
| F13 (Generic) | N/A | — | No Generic declaration was listed. Both tautologies were Concrete (App B / VII), outside scope. The new App C.A statement repeats the pattern (open item 1). |
| F14: app:bridge | FIXED | AppendixA.lean:123-152; Model/Bridge.lean | See the faithfulness table. The converter signature has exactly the paper's inputs (two core setups, u, request, new issuer/key, C, new core proof, optional extracted witness) and no predicate data or issuer secret. `preserves` = acceptance preservation on valid extraction. `closed` = new-core projection admissible; every permitted core reader has a seeded realization; the translated prover (tape = new core param, original tape, seed) is admissible for the earlier opening guarantee; every permitted earlier reader yields an admissible joint reader and binding client. Bound C+E+B, and +forge at cap for issuance. Label-map row added. |
| F14: member-wise completeness | FIXED | Members.lean:35-40 | Per-member `failure ≤ δ i` at supported u and valid local input ⇒ `familyComplete (∑ δ i)`. True by a union bound over independent members. Matches secure-composition.tex:40-41. |
| F14: coverage ⇒ μ=0 | FIXED | AppendixD.lean:39-44 | Same q (by type), same auxiliaries, same `m[J]` ⇒ `SD(new.kept, old.kept) = 0`. Issuer and credential are free. True (C and the family view coincide; the core is dropped by `retain`). Label-map now points `eq:coverage` here. |
| F14: capped keyed (q₂+7)/(t+1) | FIXED | Concrete/Attribution.lean:62-81 | M=3, three collection reads, ν_tot=1, limited residuals `ran ∧ R` and `ran ∧ L`, cutoff charge (q+7)/(t+1), counter ≤ t+1, original marginal kept. It holds by Markov on extra runs: E[S] ≤ q+6, so the stated charge is even slightly loose. Matches recovery.tex:128-131. |
| F14: multi-round tree (V) | FIXED | AppendixC.lean:12-19; Model/Tree*.lean | See the separate check below. |
| F14: App C.A beyond truth table | PARTIAL / tautological | Concrete/AppendixB.lean:29-49 | Open item 1. |
| F14: prepared-holder rate, 256-bit nonce | out of scope | — | These are App B (cores.tex:96-100) and VII.C / App C.E (`Prop.afterShows` 256-bit conjunct, Attribution.lean:32-34). Left to the VII reviewer. |
| F16 | PARTIAL (unverifiable) | Model/Examples.lean:10 | Open item 3. |
| F17 | PARTIAL (unverifiable) | Concrete/Attribution.lean:36 | The doc comment is fixed. The registers are absent from the bundle. |
| `th:replay` ℓ counts the reply itself | FIXED | Model/Replay.lean:120-133 | `layout` requires `cover width (¬compatible i w ·)` over all v, together with `¬compatible i w w`. The incompatible set therefore contains w, and `width` (=ℓ) counts it. This is the paper's convention: "same scalar challenge" (shared-oracle.tex:121; recovery.tex:60-61). It is also what the G=1 case of the ℓ/G argument needs. The ported tree code uses the same convention (`PairSlot.Bound`, TreeLayout.lean:17-19). `κ = width/|W|` and `tips = d(q+M)` are unchanged and correct (SharedOracle.lean:28-35). |
| Multi-round tree port | FIXED (clearly marked, not used) | AppendixC.lean:12-19; TreeLayout.lean:5; TreeExtraction.lean:5,134-138 | The docstrings say "linked, not stated in paper". A grep shows `multiRound` and `treeExtractionStatementK'` are referenced nowhere else, so they are no hypothesis of any paper statement. No label-map row maps to it. There are no axioms or `sorry` in the bundle. It is consistent with recovery.tex:69-73: the pair specialization gives expected runs 1+(q+M)Σℓ, worse than the pair bound. Cosmetic: it sits in `CredProofs.Paper.Lem` next to paper lemmas and is on the `Statements` surface. The docstring disambiguates it. |

## Faithfulness pass: added or changed Generic paper-statement declarations

| Declaration | Verdict | Notes |
|---|---|---|
| `Th.knowledge` (Composition.lean:20-28) | MATCHES | Budget-indexed classes at one budget. ∀ admitted writer ∃ admitted reader. Bound head+rest+bind at that budget. Premise (3) is `closes`; premise (2) is proved by `Lem.project`. No self-assumption. |
| `Th.openings` (Composition.lean:31-39) | MATCHES | Same, for `openedTrial`/`joint`. |
| `Th.issue` (Composition.lean:44-58) | MATCHES | The event is now `Explains`-based (F2). The extractor and its forwarding forger are admissible at the budget. The forger has the same cap by type. The bound is η_core+η_F+ε_bind+Adv(forward w e). The first inequality is provable via `vectorExplains`. |
| `Th.directPrivacy` (Composition.lean:62-69) | MATCHES | F1 fixed. `independentVisible` stays as a redundant premise (provable by `Lem.visibleProjection`), which is harmless. |
| `Lem.vectorExplains` (Members.lean:24-31) | MATCHES | Exactly the equivalence for the submitted packet, at the issuer's key. |
| `Lem.memberComplete` (Members.lean:35-40) | MATCHES | See above. |
| `Lem.memberIssue` (Members.lean:73-88) | MATCHES | The new event plus `publicVectors`. Bound C+Σδ+B+forge. Single classes, not scales; that is acceptable for a supporting lemma. |
| `Lem.memberDirect` (Members.lean:92-101) | MATCHES | `honestSetup` added. |
| `EditRule.attachPrivacy` (Edits.lean:37-43) | MATCHES | F4. |
| `EditRule.instantiate` (Edits.lean:47-55) | MATCHES (note) | All four conjuncts hold by unfolding (see F4). The extended experiment is `Attachment.display`, not an extended `Installation`. |
| `EditRule.changeIssuance` (Edits.lean:80-93) | MATCHES | `publicVectors` added. Reused family bound F, new core C, binding B, new issuer's forge. |
| `EditRule.extendKnowledge` (Edits.lean:97-108) | MATCHES (inert `prior`) | C+F+e+B at `final`. One binding term. |
| `EditRule.extendIssuance` (Edits.lean:112-127) | MATCHES (inert `prior`) | Same cap `cap`. Core, binding, forge and access rechecked at `final`. |
| `Lem.bridgeKnowledge` (AppendixA.lean:123-135) | MATCHES | Proof sketch checks out. Miss ⊆ new-core miss (≤C) ∪ old opening miss on the translated prover (same joint law: `both` samples the old core parameter and the seed exactly as `tape`/old setup do) (≤E) ∪ a value disagreement at some committed slot, which is a conflict because both openings are of the same C (≤B). On no conflict, old predicate validity transfers to the new messages. Family verification is unchanged because predicate proofs, C, u, s_F and q are kept. |
| `Lem.bridgeIssue` (AppendixA.lean:138-152) | MATCHES | As above, plus forge via `forward w r`: the new credential and messages ∉ log with valid auth. `reader`/`client` are plain predicates (no budget scale), a harmless inconsistency with `Th.issue`. |
| `Lem.coverage` (AppendixD.lean:39-44) | MATCHES | See above. |
| `Lem.supplementCap` (AppendixC.lean:77-87) | MATCHES | F11. |
| `Lem.multiRound` (AppendixC.lean:15-19) | MATCHES (marked port) | Not a paper statement. |
| `Ex.visibleFailure` (Limits.lean:45-60) | MATCHES | F12. The leading `appendBit` conjuncts are leftovers and still true. |
| `Ex.honestOnly` (Limits.lean:63-68) | MATCHES | F12. `maskedGame.valid` ignores the submitted bit `y.2`. On accepted outputs, though, `y.2 = k`, so any valid witness equals `y.2` and the separation is unaffected. |
| `Recovery.capped`, `Recovery.entries` (App C; Attribution.lean:39-81) | MATCHES | See above. |
| `Layout.eligible` (App C.A; AppendixB.lean:33-49) | FORMALIZATION-WRONG (tautological) | Open item 1. |

**Unchanged declarations with changed inputs, re-checked:**
- `Lem.forwardLaw` (AppendixA.lean:104) against the revised `Early`: still well-formed and true.
- `Def.issuance`/`Def.explains` (Model.lean:22,34): `explains` is now actually used.
- `Prop.bit`, `Prop.flag`, `Ex.retry`, `Ex.labelChoice` with `fair` (now `decide`): unchanged semantics, F16 caveat.
- `Th.multiuser` (`Interleaved` only gained `supplementRun`).
- `Reuse.cell` (Reuse.lean:44-64): consistent with the revised rules. It does not reference `instantiate`, which is fine because that is support.
- `Th.replay` (Replay `layout`): see above.

All of these MATCH. I found no vacuous or self-assuming hypothesis among the changed Generic statements, and no quantifier-order or bound-term error.
