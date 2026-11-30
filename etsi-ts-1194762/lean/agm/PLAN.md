# lean/agm: plan for Theorem B (AGM+ROM straight-line joint extraction)

Status: **proved (P0–P6)**, 2026-11-30. The statements were approved at revision 2 and revised
once, for R2, at revision 3 (`5f1d875`); they are frozen there. Every top theorem is proved and
the gate `scripts/check-agm.sh` exits 0. Section 7 records each phase. Section 4 (modelling
choices and assumptions) is approved.

## 1. Goal and scope

Theorem B: for `m` compact Fiat–Shamir proofs of one output, an **algebraic** prover with at most
`q` hash queries is turned, in **one run** of the prover (no rewinding, strict time), into:
- witnesses for all `m` proofs of its accepted output; or
- an explicit relation among the G1 elements it received.

The loss is `(q·ℓ + m)/N`, with `ℓ` the number of bad challenges per random-oracle query.

The relation leads either to a discrete logarithm (through rel-DL, loss `1/N`) or to the
issuer key. The witnesses give Theorem A's `StarPairs` for the same output, so `annexEntryPairs`
and `annexValidityPairs` (lean/star, imported) apply unchanged.

**In scope (G1 only):**
- the generic composition theorem over the "algebraic extraction instance" interface;
- instances whose verifier equations are G1 equations, with pairings against fixed G2 elements
  (Type 3):
  - the BBS presentation, including committed disclosures;
  - the range proof, including its bit relation;
  - the shared-G1-commitment link;
  - G1 commitment openings, covered generically by `LinForm`;
- the existing annex corollaries, reused by import.

Out of scope: relations outside G1 (e.g. device binding); use-case-specific conditions.

**One improvement over the feasibility note: `ℓ = 1`.** The note estimated `ℓ ≤ 64` by
counting conditions one at a time. Stacking all rows of a proof into one linear system leaves
one bad challenge per query, for every linear form (`LinForm.bad`, Lemma L1):
- if `X̂` is not in the span of the explained columns `M̂`, then at most one `c` puts `T̂ + c·X̂`
  in it;
- the quadratic bit relation needs no extra challenge: given the explained `D_i`, a solution of
  `M̂ w = X̂` forces `b_i(1 − b_i) = 0` when the explanations of `Y_0` and `Y_1` are independent;
  otherwise their dependence is itself an explicit relation.

So the per-query term is `q/N`, and the bound is `(q + m)/N`.

**Relation to Orrù's Theorem 9.2** (CCS 2025, ePrint 2024/1552, §9). It proves strong
simulation-extractability in AGM+ROM for linear relations `F·x = X` whose matrix `F` is a fixed
parameter of the family: `F` is not hashed, and its entries form the AGM basis. It states no
explicit bound. Our relations have prover-chosen, hashed bases (Ā and D in the BBS proof, the
`D_i` in the range proof), which lie outside that scope. Definition 9.1 (admissibility) fails for
them because a malicious prover picks the bases: for example `D := Ā` gives the kernel vector
`(1, −1)` of the `T1` row. For BBS the honest prover knows no kernel vector: `P1` and `Q_1` sit in
the target `Bv`, not in `F`. For the range proof even the honest prover knows
`(b_i, s_i, −1) ∈ ker(Uniq(F))`. Theorem B needs only knowledge soundness, with no simulation, so
the stacked span argument above suffices.

## 2. Structure (decision)

**Choice (a): a new Lake project `lean/agm` that requires `lean/star` by path.** `lean/star`
stays byte-identical: its sources, its gate and its pins are untouched.

What the project needs:
- **Packages:** `lean/agm/.lake/packages` is a local symlink (not committed) to the
  already-fetched packages folder that `lean/star` uses.
- **Manifest:** `lake-manifest.json` is `lean/star`'s, with `star` added as a path package; the
  revisions are the same, so the pins are the same (Lean 4.36, VCV-io `1527575`).
- **No network:** the gate exports `GIT_ALLOW_PROTOCOL=file`, so Lake cannot fetch.

Lake resolved this without fetching:
- `lake env` lists the shared packages and `lean/star`;
- `lean/star`'s modules build into `lean/star/.lake/build` (ignored by git).

Why (a) and not (b), which would put Star/AGM/* modules inside lean/star:
- lean/star's gate, tops and statements are approved and must not move;
- Theorem B has its own phases and gate;
- an import-only dependency makes "reuse by import, not copy" checkable.

Headers: every source carries `Copyright (c) 2026 The SIROS Foundation` and Apache-2.0. Files
adapted later from VCV-io keep VCV-io's header, add a "Modified by The SIROS Foundation, 2026"
note, and get a `NOTICE` entry. None exists yet.

## 3. The statements (Phase 0)

| Statement | Module | Content |
| --- | --- | --- |
| `theoremBStatement A` | Statements | **Theorem B** (generic). For every environment, every algebraic prover with `≤ q` hash requests and every initial basis: if every instance is `Sound` and `A.BadBound`, then `Pr[acc] − (q·A.ell + m)/N ≤ Pr[acc ∧ (AllWitnesses ∨ HasRelation)]`, from one `algRun`. |
| `theoremBPairsStatement A` | Statements | Theorem B with the conclusion `ok ∧ ∃ π₂, StarPairs A.S out π₂ ∨ HasRelation`. |
| `witnessPairsStatement A` | Statements | Witnesses of the proofs of an accepted output give `StarPairs`, through `second` (second transcripts `z + (c′ − c)·w`). |
| `linFormSoundStatement L` | Statements | **Lemma L1–L2**, generic. `Verifier`, `Respond`, `RowAssemble`, `RepSound` and `SecondExists` give `L.toAlgInst.Sound` with `ℓ = 1`. |
| `bbsLinFormStatement pd` | Bbs/Lin | The BBS proof satisfies the five conditions; `SecondExists` when `N ≥ 2^66`. |
| `bbsMeaningStatement pd` | Bbs/Lin | **Lemma L3.** See below. |
| `rangeLinFormStatement` | Range/Lin | The range proof satisfies the five conditions; `SecondExists` when `N ≥ 2^7`. |
| `rangeMeaningStatement` | Range/Lin | **Lemma L4.** See below. |
| `pedersenBindingStatement` | Link | CD-3's form over G1. |
| `linkStatement pd` | Link | **The link.** See below. |
| `relDLStatement A X P inp g` | RelDL | **R1 (Lemma L5a).** `Pr[relation whose translation is nonzero] ≤ Pr[dlogExperiment g (affReduction (relFinder A X P inp))] + 1/N`, with `g` = BP1 first among the received elements. `affReduction` is the affine form of JT20 Lemma 3 (the fixed generator added to VCV-io's `DiscreteLogRelation.reduction`). The reduction is named in the statement. |
| `annexBadBoundStatement` | Annex | One bad set per tagged hash input, `ℓ = max ℓ_B ℓ_R` (= 1). |
| `annexTheoremBStatement A IB IR` | Annex | Theorem B on Theorem A's `annexSetting A`, concluding `A3b` for every entry with the shared BBS pair. |
| `annexAgmStatement` | Annex | The same, with the BBS and range instances of this folder. |
| `honestEnvFaithfulStatement` | Bbs/Env | The honest environment's rows are right; this is R1's hypothesis. |
| `annexRelDLStatement` | Bbs/Reductions | R1 for the annex game. |
| `annexKeyRecStatement` | Bbs/Reductions | **R2 (Lemma L5b and L3 (ii)).** See below. |
| `annexConcreteStatement` | Top | **The annex composition.** See below. |

The statements that need more than one line:
- **Lemma L3** (`bbsMeaningStatement pd`). Assume `W = x·BP2`, the pairing is nondegenerate,
  `checks` holds and `Rel` holds. Then every `C_b` opens to the signed message at its index, and
  one of CD-10's alternatives holds:
  - (i) `A = (r3/r1)·Ā ≠ 0` and `(x + e)·A = B(m)`;
  - (ii) `x = −e`;
  - (iii) `B(m) = 0`.
- **Lemma L4** (`rangeMeaningStatement`). Assume `checks` and `Rel`. Then either every
  `b_i ∈ {0,1}`, `v ≤ hi − lo` and `D = Y_0·(lo + v) + Y_1·s′`, with the values computed from the
  witness (`v = vOf = Σ β_i·[b_i = 1]`, `s′ = svOf = Σ β_i·s_i`), or `bitRel` is an explicit
  nonzero relation `a·Y_0 + c·Y_1 = 0` (`a = b(1 − b) ≠ 0`, `c = −(t − (1 − b)s)` for the first
  digit that is not a bit). No escape clause is an existential that holds in every prime-order
  group.
- **Pedersen binding** (`pedersenBindingStatement`): two openings agree, or
  `(m − m′)·Y_0 + (s − s′)·Y_1 = 0` with `m − m′ ≠ 0`.
- **The link** (`linkStatement pd`). Take a BBS witness and a range witness, tied by
  `D = C_b`, the same `Y_0` and `Y_1`. Then the signed `m_j` is `lo + v` with `v ≤ hi − lo`, or
  `linkRel` (the range proof's `bitRel`, else the difference of the two openings) is an explicit
  nonzero relation between `Y_0` and `Y_1`. This is DR-TOP (B) in straight-line form.
- **R2** (`annexKeyRecStatement`). The bad event is a relation whose translation vanishes, or
  `bbsE = −x`. Its probability is at most `Pr[keyRecExperiment … (annexKeyRecReduction …)] +
  q_s²/N`. The reduction is named in the statement; it runs the prover on `W`.
- **The annex composition** (`annexConcreteStatement`):
  `Pr[acc] − (q + k + 2 + q_s²)/N − Adv_DL(R1) − Adv_keyrec(R2) ≤ Pr[acc ∧ ok ∧ A3b for every entry]`.
  In every annex statement the prover's plain input is `inp W` with `W = x·BP2` (it knows the
  issuer key), and its received elements start with BP1.

The statements rest on a few definitions:
- **The interface `AlgInst`** (one proof type) has:
  - `groups`: C1;
  - `Wit` and `rel`: the relation in G1; pairings may occur in `rel` and in the checks;
  - `ell` and `bad`: the bad set per query;
  - `extract`: witness or relation;
  - `second`: second transcripts.

  `AlgStarSetting` attaches one instance to each proof of an unchanged `StarSetting`. It adds
  `groupsOf` and `groupsOf_hashIn` (C1), and one bad set per hash input (`badOf`, `bad_sub`). The
  composition proof uses only these fields, so it does not depend on which proof types occur.
- **The game.** `algRunSt` runs the prover once. Hash queries go to a lazily sampled,
  non-programmed random oracle. The oracle records, at each new well-formed point, the prover's
  explanations and the basis length. The verifier makes its `m` queries through the same oracle,
  and extraction reads the records.
- **Relations.** `relOf` returns the first **genuine** relation the extractor found (an
  extraction at a bad challenge may return a placeholder, which it skips), and `HasRelation` is
  defined through `relOf`. R1 and R2 read `relOf`, so the composition follows from Theorem B,
  R1 and R2 as black boxes.

## 4. Modelling choices and assumptions (for Peter)

Approved 2026-11-30 (under Peter's delegation) with text corrections, which this revision applies.
Each item: what the Lean model assumes, and why.

**Modelling choices**
- **M1. The explained (algebraic) adversary over G1.** The prover is VCV-io's certified
  `GroupModel.Interaction.Adversary` with one sort, G1: every G1 element it sends, including those
  in hash inputs, carries coefficients over the G1 elements it has received (`AlgProver`). Why:
  the AGM of Fuchsbauer, Kiltz and Loss (FKL18, Def. 2.1), with Fuchsbauer, Plouviez and Seurin's
  rule for group elements in random-oracle inputs (FPS20, §2); the source of the tight bound.
  VCV-io requires validity on every reply path (equivalent up to a wrapper) and formalizes no
  efficiency.
- **M2. Type 3, no ψ.** G2 and GT values are plain data: the prover gets `W = x·BP2` as plain
  input (`inp W` in the annex statements), G1 explanations never use G2 elements, and the pairing
  appears only in the verifier's checks (`PairingData`). Why: BLS12-381 has no efficient
  homomorphism from G2 to G1. Precedents for an AGM over G1 only with Type 3: TZ23 §4 and FHLL
  App. A. FKL18 covers only symmetric pairings.
- **M3. BP1 and hash-to-curve outputs are in the basis.** The received elements start with the
  fixed G1 base point BP1 (position 0, as in FKL18 and FPS20), then the `n0` honest generators
  (uniform challenge elements). The generators' hash-to-curve labels are registered: hash-to-curve
  at such a label returns the generator's position (hash_to_curve is deterministic). A new label
  gets the next fresh uniform element; a repeated label returns its first position (`honestEnv`).
  Why: `hash_to_curve_g1` is a random oracle into G1 (annex c)); FKL18 adds random-oracle outputs
  to the list of received elements.
- **M4. Issued `A_j` are in the basis, with an honest issuer.** For a requested scalar vector,
  the issuer returns `A = (x + e)⁻¹·B(m)` with `e` uniform per distinct vector. A repeated vector
  returns the same `e` and nothing new. `x + e = 0` gives `none` (`honestEnv`, `signImpl`). Why:
  annex d) (honest issuer), and BBS-15 derives `e` by hashing the key and the messages (annex c)).
  Differences from CoreSign, all harmless (negligible, or in R1's bucket): the issuer signs any
  scalar vector (the messages are scalars, not octets; `zip` truncates a longer vector), `x` and
  `e` range over all of `F` including 0 (the annex requires `[1, r − 1]`), and `B(m) = 0` is
  signed too.
- **M5. A non-programmed ROM.** Challenges are lazily sampled and uniform. Explanations are
  recorded at the first well-formed query. The oracle is keyed by the hash input together with
  its group arguments. This is **our modelling rule** (C3), not a fact about the real hash, whose
  octets alone define the oracle point: a request whose group arguments differ from the input's
  points gets its own uniform answer at a key that no verifier and no extraction reads. It is
  harmless, and for well-formed requests the model's oracle is the real one. Programming is never
  needed, since there are no simulated proofs.
- **M6. Group-level verifier models.** `Bbs.fs` is Annex A CoreProofVerify after parsing
  (ProofVerifyInit, the checks of `valid_proof_tuple` including the nonzero challenge, the pairing
  check). `Range.fs` is range_proof_verify with the instance's bounds. The octet encodings, the
  challenge inputs and the context binding stay in the ACL2 model (CD-5, CD-6, CD-7, NP-4, RP-7),
  and enter here only as C2. **Omitted statement-level BBS checks** (carried by the verifier's
  own data, by `ok`, or by ACL2): `valid_generators` (distinct, not the identity, not `P1`), the
  validity of `W`, the disclosed-index bookkeeping (`valid_indexes`, `disjoint`), and `domain` as
  the hash of the public key, the generators and the header (a free scalar here). As for
  Theorem A, the Lean–ACL2 link is by matching statements.
- **M7. The statements' generators are the verifier's own.** `ao.stmtB` and `ao.stmtR` give the
  generators that verify_presentation derives from `api_id`, not values chosen by the prover.
  **M7 is not a Lean hypothesis:** no statement ties the generators and `domain` of `ao.stmtB` to
  the game's generators and `ip`. `A3b` does not need the tie; the DR-TOP reading does, so it is a
  matching obligation.

**The conditions C1–C5**
- **C1. Strong Fiat–Shamir.** Every G1 element of the statement and of the first message is in
  the hash input: `groups`, `groupsOf`, `groupsOf_hashIn`. For BBS this is `c_arr` and `ctx`
  (A.5.7.5); for the range proof it is `range_challenge` (A.7.3.5). The fixed generators are
  listed too, since the prover can always explain them.
- **C2. Injective hash inputs** (`StarSetting.hashIn_inj`, Theorem A's): CD-6 and RP-7 (a). At
  the octet level this holds up to hash collisions (the generators, the public key and the header
  reach the challenge input only through `domain`, NP-4): collision resistance is used through C2
  and discharged in ACL2. Per-input bad sets (`badOf`, `bad_sub`) use the tags, i.e. domain
  separation (MM-4).
- **C3. AGM over G1, including the points inside octet hash inputs.** That those points must be
  explained is **our modelling rule**; no source states it for points encoded in octet strings
  (FPS20's typed oracle `G × {0,1}*` is the closest).
- **C4. Honest issuer** (M4). R1's reduction plays the issuer with the key, so it can translate
  the `A_j`. R2's reduction uses the signing oracle.
- **C5. Uniform challenges on the scalar field** (M5). `hash_to_scalar` is a random oracle onto
  `F`.

**Statement-level hypotheses**
- **Field size:** `2^66 ≤ |F|` (BBS `SecondExists` and the composition) and `2^7 ≤ |F|` (range
  `SecondExists`). They follow from b)'s prime order `r ≈ 2^255`.
- **`ip.WF n0`:** `P1`, `Q_1` and the `H_j` at distinct positions among the `n0` generators (b),
  NP-6's distinct generators). R2's polynomial argument needs it.
- **Budgets:** the hash bound `q`; the hash-to-curve budget `nh` (fresh labels; beyond it the
  model would answer 0, which R2 must exclude); the issuance bound `q_s`, with the birthday term
  `q_s²/N` for colliding `e`.
- **The link's ties:** `sR.D = C_b` (`b < N`), the same `Y_0` and `Y_1`. This is DR-TOP's tie
  (EV-3′), not an annex assumption.
- **The prover's plain data:** its plain input, its closures and the environment's plain replies
  carry no G1 elements (VCV-io's caveat, `Interaction.lean`; FKL18 §2.1). `honestEnv` complies;
  the input type `Inp` is unconstrained, and the AGM reading (NEW-1) assumes it.
- **Efficiency is not formalized.** The reductions use `Classical.choose`, and running times
  (tightness) are paper arguments. R2's reduction adds `O(q_s)` group operations (the key checks)
  and `O(q_s²)` field operations (the roots of `keyPoly`, naively).

**Hypotheses that stand for annex assumptions (A.9.3)**
- **a) "BBS signatures cannot be forged and the secret key cannot be recovered".** Only the key
  half is used: `keyRecExperiment` is the right-hand side of R2 and the term `Adv_keyrec` of the
  composition. The forgery half is not used, since witnesses (and `A3b`) are not "issued"
  credentials. It enters downstream, in ACL2 (DR-TOP), as for Theorem A.
- **b) "discrete logarithms are hard … no relation among the generators … can be found".**
  - The DL clause: `DiffieHellman.dlogExperiment` with the fixed base point BP1 on the right of R1,
    and the term `Adv_DL` of the composition. For uniform generators (M3) the relation clause
    follows from the DL clause (JT20 Lemma 3, in its affine form with BP1 in the basis).
  - Prime order: `F` is a field and G1 an `F`-module.
  - Bilinear: the type of `pair`.
  - Nondegenerate: L3's hypothesis `∀ a, pair a BP2 = 0 → a = 0`.
  - G2 cyclic: `W = x·BP2`.
  - `g ≠ 0`, `BP2 ≠ 0`: R1, R2 and the composition.
- **c) "hash_to_scalar, hash_to_curve_g1 and expand_message behave as random oracles".**
  - The challenge oracle: `handler` and `verifyAt`.
  - Hash-to-curve: uniform challenge elements (M3).
  - The derivation of `e`: uniform per vector (M4).
  - c)'s Fiat–Shamir clause is **not** used: Theorem B replaces it by the AGM argument.
  - Collision resistance: used through C2 and discharged in ACL2 (MM-2, NP-4, RP-7).
- **d) "the issuer is honest"**: M4 and C4.

**New assumptions beyond these (flagged, approved)**
- **NEW-1. The algebraic group model itself** (M1, C3). Annex A.9.3 has no counterpart; Theorem A
  (plain ROM) does not need it. FKL18 forbids outputting obliviously sampled elements, but
  readmits oblivious sampling, without loss of generality, through an oracle whose outputs join
  the received elements; our hash-to-curve is such an oracle. What the model excludes: G1 points
  obtained other than through a modelled oracle (e.g. by decoding octets and clearing the
  cofactor), and unexplained points inside hash inputs (C3, our rule). Caveats:
  - FKL18 leaves open whether the AGM is instantiable: iO with algebraic non-extractable one-way
    functions would invalidate it;
  - the knowledge-of-exponent assumption holds by definition in the AGM, so it is a
    knowledge-type idealization;
  - producing explanations has a cost, which matters for reductions that receive many group
    elements; efficiency is not formalized here;
  - VCV-io's caveat: games must not hide G1 elements in plain data (see above);
  - not verified locally ([A]): Lipmaa–Parisella–Siim's AGM with oblivious sampling (TCC 2023),
    Katz–Zhang–Zhou (ASIACRYPT 2022), Jaeger–Mohan (CRYPTO 2024), ePrint 2026/466.
- **NEW-2. Reading of a)'s key half.** The key-recovery adversary gets the G1 base point, the
  generators (uniform multiples of it), `W` and a chosen-message signing oracle. A.9.3 a) does not
  state the adversary's resources. This is consistent with the unforgeability games of TZ23
  (Figs. 1 and 6) and CHT26 (Figs. 3 and 4), and a weaker goal than SUF-CMA. Key recovery needs
  no AGM: TZ23's simulation (Fig. 7) reduces it to `q_s`-DL, with an `O(q_s²)` simulation cost.
  Since revision 3, `keyRecExperiment` hands the adversary `n0 + nh` uniform multiples of the base
  point (the first `n0` are the generators, from which the signing oracle is built), so that the
  reduction reads its hash-to-curve answers by slot, as `honestEnv` does. The further `nh` are
  independent of the key and of the signing oracle: an adversary given only the `n0` generators
  samples its own multiples and runs the `n0 + nh` version unchanged, so the two experiments are
  equivalent with no loss.
- **NEW-3. Type 3** (M2) is a property of BLS12-381 that A.9.3 b) does not state. Precedents for
  the AGM over G1 only: TZ23 §4 and FHLL App. A; FKL18 covers only symmetric pairings.

## 5. Phases, modules and effort

Calibration: Theorem A took about 70 minutes of agent time for phases P2–P5, plus about 1 h of
pinning and building and the review rounds. It is about 3,000 lines in 29 modules. It was fast
because VCV-io had the probability core.

Theorem B's analogue is VCV-io's tight Schnorr AGM reduction (`Schemes/Schnorr/AGM`):
- `Reduction`: the single pass with the first live explanation;
- `Probability`: the exceptional-challenge bound `(qH + 1)/N`;
- `Soundness`: the induction over certified runs, `simulate_valid`.

VCV-io also has `DiscreteLogRelation.experiment_le` for R1; R1 needs its affine form (BP1 in the
basis), a small extension of the same proof. What is new is mathematics: the span argument, the
two instances' index bookkeeping, and R2's coupling and polynomial argument.

| Phase | Work | Reuse | Agent time | Wall clock (with review) |
| --- | --- | --- | --- | --- |
| P0 | statements, structure, gate (this commit) | lean/star by import | done | done |
| P1 | `linFormSound` (L1–L2): span lemma, one bad value, residual relation, second transcripts | Mathlib (`Finset.sum`, linear algebra on `ℕ → F`) | 1–2 h | 0.5 day |
| P2 | `theoremB`: handler invariant (explanations valid at the query, first entry kept), bad event `≤ (q·ℓ + m)/N`, acceptance ⇒ cached entry; `witnessPairs`, `theoremBPairs` | adapt `Schnorr/AGM/{Reduction,Probability,Soundness}` (NOTICE entries) | 3–5 h | 1 day |
| P3 | instances: `bbsLinForm`, `rangeLinForm` (index bookkeeping), `bbsMeaning` (L3), `rangeMeaning` (L4), `pedersenBinding`, `link` | `Star` instance glue | 2–4 h | 0.5–1 day |
| P4 | annex: `annexBadBound`, `annexTheoremB`, `annexAgm` (through `annexEntryPairs`) | `Star.Instance.Annex` | 1 h | 0.25 day |
| P5 | reductions: `honestEnvFaithful`, `relDL` (event ⊆ affine rel-DL experiment, then the affine form of `experiment_le`), `annexRelDL`, `annexKeyRec` (couple the `honestEnv` run with the `signEnv` run; root of `keyPoly`; collisions of `e`) | `DiscreteLogRelation` | 4–8 h | 1–1.5 days |
| P6 | `annexConcrete` (the composition) | — | 1–2 h | 0.25 day |

Total: about 12–22 h of agent time, **3–5 days of wall clock**, about 2,500–3,500 lines of
proofs in 15–20 more modules (each under 250 lines and 60 s).

**Generic versus annex-specific.** The generic form adds the interface and the generic
linear-form lemma, about 0.5 day. An annex-specific Theorem B would inline them, but it would
need the same span argument twice (BBS and range) inside one composition proof. The estimates are
about the same: generic 3–5 days, annex-specific 2.5–4.5 days. The generic form is the plan.

## 6. Risks

1. **R2's coupling (P5), highest.** The honest-environment run and the reduction's run must be
   shown to have the same distribution: generators, hash-to-curve answers, issuance with the same
   key, the same random oracle. Then the root argument needs distinct `e`. Mitigation: state the
   coupling as one `evalDist` equation of the two `algRunSt` runs projected to the event.
2. **The probability step of Theorem B (P2).** It needs an invariant over certified runs whose
   state type depends on the environment. Theorem A's experience: `simp` on dependent `StateT`
   terms needs explicit rewrites. Mitigation: follow VCV-io's `simulate_valid` and
   `handler_spec` pattern.
3. **Index bookkeeping (P3).** `List.getD`, `zip` and `idxOf` lemmas for the BBS layout. The
   positions are fixed by `groups`, and `checks` gives the lengths.
4. **AGM caveats (NEW-1).** These are for the paper, not for the Lean proof.
5. **Module time.** Each module must stay under 60 s; the current slowest is 2.3 s.

## 7. Phase 0 record

- **VCV-io modules built** (pin `1527575`, shared packages), under the 22 G cap with
  `LEAN_NUM_THREADS=2`:
  - built: `GroupModel.Interaction`, `HardnessAssumptions.DiscreteLogRelation` and their
    unbuilt dependencies (`DiscreteLogRelation.Algebra`, `DiscreteLogRelation.RandomOracle`,
    `DiffieHellman`, `SecExp.Measure`, `EvalDist.Monad.Bool`, `ToMathlib…SchwartzZippel`,
    `SampleableType.SchwartzZippel`): 9 modules, each 1.1–3.5 s;
  - wall time 14 s; peak resident memory of all `lean`/`lake` processes 3.6 GB.
- **lean/star as a path dependency:** its 29 modules built into `lean/star/.lake/build` in one
  `lake build Agm` (at most 7.8 GB peak over parallel processes). Its sources are unchanged.
- **Gate** (`CAP=… FRESH=1 scripts/check-agm.sh`):
  - exit 3, wall time 80 s;
  - 17 modules, slowest 2.3 s (`Agm.Bbs.Reductions`);
  - axiom audit: 533 declarations, none depending on an axiom other than `propext`,
    `Classical.choice`, `Quot.sound`;
  - 18 tops PENDING; the two glue theorems print `[propext, Quot.sound]` and
    `[propext, Classical.choice, Quot.sound]`.
- **Revision 1** (review fixes B1–B9): no further VCV-io module needed; the gate exits 3 again
  (81 s, 17 modules, slowest 2.3 s, 552 declarations with the same three axioms, 18 tops
  PENDING).
- **Revision 2** (m1: the BBS pair as its own conjunct in `annexTheoremBStatement` and
  `annexConcreteStatement`): gate exit 3. The definition and statement files are frozen from
  here; each phase diffs them.
- **P1** (`linFormSound`, Lemma L1–L2), about 20 minutes of agent time: `Agm/Proofs/EvalV.lean`,
  `Agm/Proofs/LinearSound.lean`; gate exit 3 (19 modules, slowest 2.3 s
  `Agm.Proofs.LinearSound`; 575 declarations, standard axioms; 17 tops pending).
- **P2** (`theoremB`, `witnessPairs`, `theoremBPairs`), about 1 h 15 min of agent time:
  `Agm/Proofs/{GameInv,Handler,Simulate,Verify,RunSound,TheoremB,Pairs}.lean`; gate exit 3
  (26 modules, slowest 2.3 s; 624 declarations, standard axioms; 14 tops pending).
- **P3** (the instances: `rangeLinForm`, `rangeMeaning` (L4), `bbsLinForm`, `bbsMeaning` (L3),
  `pedersenBinding`, `link`), about 1 h of agent time:
  `Agm/Proofs/{InstCommon,RangeLin,RangeRep,RangeMeaning,BbsLin,BbsIndex,BbsRep,BbsMeaning,LinkProof}.lean`;
  gate exit 3 (35 modules, slowest 3.3 s `Agm.Proofs.BbsLin`; 749 declarations, standard axioms;
  8 tops pending). Every P3 statement was proved as frozen.
- **P4** (`annexBadBound`, `annexTheoremB`, `annexAgm`), about 10 minutes of agent time:
  `Agm/Proofs/AnnexProof.lean`. `annexAgmStatement` keeps the instances' soundness as hypotheses,
  so `annexAgm` is `annexTheoremB` for the two instances; `Bbs.instSound` (`N ≥ 2^66`),
  `Range.instSound` and `annexAgm_ell` (`ℓ_max = 1`) discharge them for P6. Gate exit 3
  (36 modules, slowest 3.5 s `Agm.Proofs.BbsLin`; 757 declarations, standard axioms; 5 tops
  pending).
- **P5, part 1** (`honestEnvFaithful`, `relDL`, `annexRelDL`), about 45 minutes of agent time:
  `Agm/Proofs/{EnvFaithful,AffDL,Track,RelDLProof}.lean`. `AffDL.lean` adapts VCV-io's
  `DiscreteLogRelation.experiment_le` to the affine form (NOTICE entry, VCV-io header kept).
  Gate exit 3 (40 modules, slowest 3.4 s `Agm.Proofs.BbsLin`; 792 declarations, standard
  axioms; 2 tops pending: `annexKeyRec`, `annexConcrete`).
- **Revision 3** (approved option B for R2; frozen files `Agm/Bbs/{Env,KeyRec,Reductions}.lean`,
  `Agm/Top.lean`): `keyRecExperiment` gives the adversary `n0 + nh` uniform multiples of `g` and
  builds the signing oracle from the first `n0`; `signEnv` reads its hash-to-curve answers by slot
  from them, as `honestEnv` does (`RState.slot`); `HState` has the ghost field `issued`. The
  events and bounds of every statement are unchanged; `annexKeyRecStatement` and
  `annexConcreteStatement` pass `nh` to `keyRecExperiment` and `annexKeyRecReduction`. The frozen
  set is revision 3 from here.
- **P5, part 2** (`annexKeyRec`, R2, on revision 3), about 5 h 30 min of agent time:
  `Agm/Proofs/{Nest,R2Lift,R2Step,R2Annex,R2Poly,R2Inv,R2Psum,R2Coord,R2Slot,R2Coll,BindBound,
  R2Proof}.lean`. The coupling: the signing oracle's simulation moves inside the reduction's run
  (`simulateQ_nest`), the frozen environments' runs are those of transparent copies (`track_eq`,
  `sign_eq`, `algRunSt_map`), and VCV-io's state projection carries one step's correspondence
  (`env_couple`) to whole runs (`annex_couple`). The algebra: the honest run's structure
  (`algRunSt_inv`), the hash-to-curve budget (`algRunSt_slot`) and `keyrec_alg` put the key among
  `keyPoly`'s roots; colliding `e` cost `q_s²/N` (`algRunSt_coll`). Gate exit 3 (52 modules,
  slowest 3.6 s `Agm.Proofs.BbsLin`; 959 declarations, standard axioms; 1 top pending:
  `annexConcrete`).
- **P6** (`annexConcrete`), about 40 minutes of agent time: `Agm/Proofs/Concrete.lean`. For each
  key and challenge vector, an accepted run gives the pairs and A3b (`annex_good`), R1's or R2's
  event, or Theorem B's loss `(q + k + 1)/N` (`run_point`, with `Bbs.instSound` for `N ≥ 2^66`
  and `ℓ = 1`); integrating over the challenge vector and the key, R1 (`annexRelDL`,
  `honestEnvFaithful`) and R2 (`annexKeyRec`) give the bound. R1's statement samples the
  challenge vector with VCV-io's `FinEnum` function instance and the composition with the `Fin`
  instance; both are uniform (`prEvent_sample_congr`).
