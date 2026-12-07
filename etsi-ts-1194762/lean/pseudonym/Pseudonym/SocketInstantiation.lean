-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.Prover
import Pseudonym.Predictability
import Socket.Proofs.S2
import Socket.Proofs.Unforge.Theorem
import Socket.Proofs.S3.Theorem
import Socket.Proofs.ZK.Theorem
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card

/-!
The pair socket with a distinguished pseudonym slot. Slot 0 is BBS, slot 1 is
pseudonym/1, and the remaining dependent slots may use any pair contract. The
algebraic relation is on decoded points and scalars. The octet verifier must
provide the corresponding scope, proof, and EV-3 position map. Its `ok` check
covers encoded-only checks such as canonical parsing and the registry verifier
identifier. Challenge-input injectivity for a digest encoding is conditional
on excluding the PM-7/EV-2 collision alternative.
-/

namespace Pseudonym

open Socket Star OracleComp OracleSpec ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- Profile parameters shared by every pseudonym statement in a socket. -/
structure ScopeConfig (F G : Type) where
  scopePoint : List UInt8 → G
  scopeScalar : List UInt8 → F
  basePoint : G

/-- The decoded A.7.4.4 statement. The algebraic view derives its scope
    point and scalar from the transcript parameters and takes its base point
    from the profile. PM-7 gives the alternative for colliding envelopes. -/
structure ScopedStatement (F G : Type) (k : ℕ) (Nonce : Type) (scope : ScopeConfig F G) where
  commits : Fin k → G
  nym : G
  nonce : Nonce
  index : ℕ
  attributeName : List UInt8
  params : List UInt8
  envDigest : List UInt8

variable {Nonce : Type} {scope : ScopeConfig F G}

/-- Recover the algebraic verifier statement from the canonical public fields. -/
def ScopedStatement.view (s : ScopedStatement F G k Nonce scope) : Statement F G k where
  op := scope.scopePoint s.params
  z := scope.scopeScalar s.params
  bp1 := scope.basePoint
  commits := s.commits
  nym := s.nym

/-- The nonconstant fields of the typed A.7.4.4 transcript. The scope bases are
    derived from the parameters. The point encodings and constant tags are
    supplied by the octet-layer encoder. -/
abbrev ChallengeFields (G : Type) (k : ℕ) (Nonce : Type) :=
  ℕ × List UInt8 × List UInt8 × List UInt8 × Nonce × (Fin k → G) × G × First G k

def ScopedStatement.challengeFields (s : ScopedStatement F G k Nonce scope) (a : First G k) :
    ChallengeFields G k Nonce :=
  (s.index, s.attributeName, s.params, s.envDigest, s.nonce, s.commits, s.nym, a)

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The typed challenge fields determine the statement and first message for a
    fixed scope configuration. -/
theorem ScopedStatement.challengeFields_injective :
    Function.Injective (fun sa : ScopedStatement F G k Nonce scope × First G k =>
      sa.1.challengeFields sa.2) := by
  rintro ⟨⟨c₁, n₁, ν₁, i₁, a₁, p₁, d₁⟩, f₁⟩ ⟨⟨c₂, n₂, ν₂, i₂, a₂, p₂, d₂⟩, f₂⟩ h
  simp only [ScopedStatement.challengeFields, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

noncomputable def scopedFS (pg : PedGens G) :
    CompactFS (ScopedStatement F G k Nonce scope) (Proof F k) (First G k) F where
  checks s := (fs pg).checks s.view
  firstMsg s := (fs pg).firstMsg s.view
  chal s := (fs pg).chal s.view

def scopedMeaning : Meaning F G (ScopedStatement F G k Nonce scope) where
  commits s := (meaning (F := F)).commits s.view
  iss s := (meaning (F := F)).iss s.view
  Wit := Openings F k
  rel s := (meaning (F := F)).rel s.view
  Brk := Empty
  breaks _ b := b.elim

def scopedExtractor (s : ScopedStatement F G k Nonce scope) (p q : Proof F k) :
    (scopedMeaning (F := F) (G := G) (k := k) (Nonce := Nonce) (scope := scope)).Result :=
  extractor s.view p q

theorem scopedPairSound [DecidableEq F] (pg : PedGens G) :
    PairSound (scopedFS (Nonce := Nonce) (scope := scope) pg) (slot1 (id : F → F) 1)
      scopedMeaning pg (scopedExtractor (k := k)) := by
  intro s p q h
  exact pairSound pg s.view p q h

omit [Field F] in
theorem scalarSlotBound [DecidableEq F] [Fintype F] : (slot1 (id : F → F) 1).Bound := by
  intro c
  refine ⟨by simp [slot1], ?_⟩
  have he : (Finset.univ.filter fun x => (slot1 (id : F → F) 1).compat c x = false) = {c} := by
    ext x
    simp only [slot1, id, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, decide_eq_false_iff_not, not_not]
    exact eq_comm
  rw [he, Finset.card_singleton]
  rfl

/-- A dependent family of slots. The two initial types are BBS and pseudonym;
    each subsequent slot retains its original types. -/
abbrev WithPseudonym {n : ℕ} (bbs pm : Type) (rest : Fin n → Type) : Fin (n + 1 + 1) → Type :=
  Fin.cases bbs (Fin.cases pm rest)

abbrev pmIndex (n : ℕ) : Fin (n + 1 + 1) := (0 : Fin (n + 1)).succ

section pair

variable {L n : ℕ} {StB PfB CmB : Type} {StR PfR CmR : Fin n → Type} {H Out : Type}
  {S : StarSetting (n + 1 + 1)
    (WithPseudonym StB (ScopedStatement F G k Nonce scope) StR)
    (WithPseudonym PfB (Proof F k) PfR)
    (WithPseudonym CmB (First G k) CmR) H F Out}
  {I : Issuer F G L}

/-- The typed specialization of the verifier/slot/meaning/extractor at index 1.
    These equalities match implementations, with no soundness premise on the
    distinguished plugin. The other slots keep their separate contracts. -/
structure PairMatch [DecidableEq F] (X : PairSocket F G L (n + 1) S I) : Prop where
  verifier : S.fs (pmIndex n) = scopedFS X.pg
  slot : X.slot (pmIndex n) = slot1 (id : F → F) 1
  meaning : X.meaning 0 = scopedMeaning
  extractor : HEq (X.ext 0) (scopedExtractor (F := F) (G := G) (k := k) (Nonce := Nonce) (scope := scope))

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The hash-input multiplicity is one when the encoded PM input has its own
    tag and the remaining slots already have distinct inputs. The check is
    across possible outputs, as required by the extractor. -/
theorem pmHashMultOne {Tag : Type} (tag : H → Tag) (pmTag : Tag)
    (encode : ChallengeFields G k Nonce → H)
    (hencode : ∀ s a, S.hashIn (pmIndex n) s a = encode (s.challengeFields a))
    (htag : ∀ fields, tag (encode fields) = pmTag)
    (hotherTag : ∀ i, i ≠ pmIndex n → ∀ o, tag (S.hashOf i o) ≠ pmTag)
    (hother : ∀ i j, i ≠ pmIndex n → j ≠ pmIndex n → ∀ o o',
      S.hashOf i o = S.hashOf j o' → i = j) : HashMult S 1 := by
  have hpmTag : ∀ o, tag (S.hashOf (pmIndex n) o) = pmTag := by
    intro o
    unfold StarSetting.hashOf
    rw [hencode]
    exact htag _
  intro x
  refine (Set.ncard_le_one).mpr ?_
  rintro i ⟨o, ho⟩ j ⟨o', ho'⟩
  have he : S.hashOf i o = S.hashOf j o' := ho.trans ho'.symm
  by_cases hi : i = pmIndex n
  · subst i
    by_contra hj
    exact hotherTag j (Ne.symm hj) o' ((congrArg tag he).symm.trans (hpmTag o))
  · by_cases hj : j = pmIndex n
    · subst j
      exact (hotherTag i hi o ((congrArg tag he).trans (hpmTag o'))).elim
    · exact hother i j hi hj o o' he

private theorem transportPairSound {St Pf Cm : Type} {v : CompactFS St Pf Cm F}
    {slot : PairSlot F} {pg : PedGens G} {M M' : Meaning F G St}
    {ex : St → Pf → Pf → M.Result} {ex' : St → Pf → Pf → M'.Result}
    (hm : M = M') (he : HEq ex ex') (hs : PairSound v slot M' pg ex') :
    PairSound v slot M pg ex := by
  cases hm
  rw [heq_iff_eq.mp he]
  exact hs

variable [DecidableEq F]

theorem distinguishedSound (X : PairSocket F G L (n + 1) S I) (h : PairMatch X) :
    PairSound (S.fs (pmIndex n)) (X.slot (pmIndex n)) (X.meaning 0) X.pg (X.ext 0) := by
  rw [h.verifier, h.slot]
  exact transportPairSound h.meaning h.extractor (scopedPairSound X.pg)

/-- Soundness of the entire plugin collection from the algebraic PM proof and
    the contracts of the remaining plugins. -/
theorem plugSound (X : PairSocket F G L (n + 1) S I) (h : PairMatch X)
    (hrest : ∀ p : Fin (n + 1), p ≠ 0 →
      PairSound (S.fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p)) : X.PlugSound := by
  intro p
  by_cases hp : p = 0
  · subst p
    exact distinguishedSound X h
  · exact hrest p hp

variable [Fintype F]

theorem slotBounds (X : PairSocket F G L (n + 1) S I) (h : PairMatch X) (ell : ℕ)
    (hell : 1 ≤ ell)
    (hrest : ∀ i, i ≠ pmIndex n → (X.slot i).Bound ∧ (X.slot i).ell ≤ ell) :
    ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ell := by
  intro i
  by_cases hi : i = pmIndex n
  · subst i
    rw [h.slot]
    exact ⟨scalarSlotBound, hell⟩
  · exact hrest i hi

variable [DecidableEq H] [SampleableType F] [Inhabited F]

/-- S2 with the distinguished PM obligations discharged. The upper bound on
    multiplicity is supplied by the profile's tag and entry-index separation. -/
theorem pmS2Pair (X : PairSocket F G L (n + 1) S I) (h : PairMatch X) (d ell : ℕ)
    (hell : 1 ≤ ell)
    (hslot : ∀ i, i ≠ pmIndex n → (X.slot i).Bound ∧ (X.slot i).ell ≤ ell)
    (hrest : ∀ p : Fin (n + 1), p ≠ 0 →
      PairSound (S.fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p)) :
    HashMult S d → X.CoreSound → X.Wired →
      ∀ (key : I.K) (Pv : OracleComp (ProverSpec H F) Out) (q : ℕ),
        IsQueryBoundP Pv (· matches .inr _) q →
        letI : UniformAnswerMeasure ((Unit →ₒ F) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
        Pr{let b ← starVerifyRun S Pv}[b = true] -
          (d * (q + (n + 1 + 1)) * ell : ℝ≥0∞) / Fintype.card F ≤
        Pr{let r ← socketExtractor S (fun i => (X.slot i).compat) Pv q}[∃ o π₂,
          r.1 = some (o, π₂) ∧ S.ok o = true ∧
          (X.pkOf (S.stmt 0 o) = I.pk key → X.JointConclusion key o π₂)] := by
  intro hd hcore hwired key Pv q hq
  have hs := Socket.s2Pair X d ell hd (slotBounds X h ell hell hslot) hcore
    (plugSound X h hrest) hwired key Pv q hq
  push_cast at hs ⊢
  exact hs

/-- EV-3 decoding of the designated pseudonym attribute. The `k` positions in
    `coreC` are ordered as in the plugin view. Each position selects the stated
    index in `cidx`, never a default on a failed lookup. The accepted bytes'
    pseudonym point is `stmt.nym`. -/
structure EncodedWiring (X : PairSocket F G L (n + 1) S I) where
  position : Out → Fin k → ℕ
  messageIndex : Out → Fin k → Fin L
  nymOctets : Out → List UInt8
  pointOctets : G → List UInt8
  nymMatches : ∀ o, S.ok o = true →
    nymOctets o = pointOctets (S.stmt (pmIndex n) o).nym
  positions : ∀ o, X.wire 0 o = List.ofFn (position o)
  indexAt : ∀ o i, (X.cidx (S.stmt 0 o))[position o i]? = some (messageIndex o i)

/-- The extra conclusion projected from the socket's joint extraction on a
    signature branch. The nym is the linear combination of signed messages at
    the decoded attribute indices, unless two different Pedersen openings of
    the same commitment are exhibited. -/
def SignedNym (X : PairSocket F G L (n + 1) S I) (W : EncodedWiring X) (o : Out)
    (π₂ : (i : Fin (n + 1 + 1)) → WithPseudonym PfB (Proof F k) PfR i) : Prop :=
  ∀ (m : Fin L → F) (A : G) (e : F) (opsC : List (F × F)),
    X.coreRes o (π₂ 0) = .sig opsC m A e →
    let s := S.stmt (pmIndex n) o
    let ops := List.ofFn (extract (S.proof (pmIndex n) o) (π₂ (pmIndex n)))
    (∃ a b, (a, b) ∈ ops.zip ((X.wire 0 o).map fun j => opsC.getD j (0, 0)) ∧ PedRel X.pg a b) ∨
    let nym := polynomialValue (scope.scopeScalar s.params) (fun i => m (W.messageIndex o i)) •
      scope.scopePoint s.params
    s.nym = nym ∧ W.nymOctets o = W.pointOctets nym

omit [DecidableEq F] [Fintype F] [SampleableType F] [Inhabited F] in
private theorem coreMessageAt {cidx : List (Fin L)} {opsC : List (F × F)} {m : Fin L → F}
    {position : ℕ} {j : Fin L} (hfst : opsC.map Prod.fst = cidx.map m)
    (hj : cidx[position]? = some j) : (opsC.getD position (0, 0)).1 = m j := by
  have h := congrArg (fun l : List F => l[position]?) hfst
  simp only [List.getElem?_map, hj, Option.map_some] at h
  rw [List.getD_eq_getElem?_getD]
  cases hc : opsC[position]? with
  | none => simp [hc] at h
  | some a => simpa [hc] using h

omit [DecidableEq H] [SampleableType F] [Inhabited F] in
/-- PM-4 and EV-3 give the signed nym even for an arbitrary canonical recovered
    scalar vector. Successful historical issuance is relevant to the generic
    unforgeability game, but is unnecessary for this algebraic equality. -/
theorem signedNym_of_pairs (X : PairSocket F G L (n + 1) S I) (h : PairMatch X)
    (W : EncodedWiring X) (hcore : X.CoreSound) (hwired : X.Wired) (key : I.K)
    (o : Out) (π₂ : (i : Fin (n + 1 + 1)) → WithPseudonym PfB (Proof F k) PfR i)
    (hok : S.ok o = true) (hpk : X.pkOf (S.stmt 0 o) = I.pk key)
    (hpairs : CompatPairs S X.slot o π₂) : SignedNym X W o π₂ := by
  intro m A e opsC hsig
  have hc := hcore key (S.stmt 0 o) (S.proof 0 o) (π₂ 0) hpk (hpairs 0)
  change coreHolds X.sg X.pg (I.sk key) X.dom X.coreC X.cidx X.discl (S.stmt 0 o)
    (X.coreRes o (π₂ 0)) at hc
  rw [hsig] at hc
  obtain ⟨hC, hfst, _, _⟩ := hc
  obtain ⟨hpos, hcom⟩ := hwired o hok 0
  let s := S.stmt (pmIndex n) o
  let p := S.proof (pmIndex n) o
  let q := π₂ (pmIndex n)
  let w := extract p q
  have hp : CompatPair (scopedFS X.pg) (slot1 (id : F → F) 1) s p q := by
    have hp := hpairs (pmIndex n)
    rw [h.verifier, h.slot] at hp
    exact hp
  have he : representation X.pg s.view w = s.view.target :=
    extracted_image X.pg s.view p q hp.1.2.2.1 hp.1.2.2.2
  have ho : List.Forall₂ (Opens X.pg) (List.ofFn s.view.commits) (List.ofFn w) :=
    ((scopedPairSound X.pg) s p q hp).1
  have hd : List.ofFn s.view.commits = (X.wire 0 o).map fun b => (X.coreC (S.stmt 0 o)).getD b 0 := by
    simpa only [h.meaning, scopedMeaning, meaning] using hcom
  rw [hd] at ho
  have hL := forall₂_wire hC hpos
  let coreOps := (X.wire 0 o).map fun b => opsC.getD b (0, 0)
  change (∃ a b, (a, b) ∈ (List.ofFn w).zip coreOps ∧ PedRel X.pg a b) ∨ _
  by_cases hdiff : ∃ a b, (a, b) ∈ (List.ofFn w).zip coreOps ∧ a ≠ b
  · obtain ⟨a, b, hab, hne⟩ := hdiff
    obtain ⟨_, ha, hb⟩ := zip_opens_same ho hL a b hab
    exact Or.inl ⟨a, b, hab, pedRel_of_opens ha hb hne⟩
  · right
    push Not at hdiff
    have heq : List.ofFn w = coreOps :=
      eq_of_zip_eq (ho.length_eq.symm.trans hL.length_eq) hdiff
    have heq' : w = fun i => opsC.getD (W.position o i) (0, 0) := by
      apply List.ofFn_injective
      change List.ofFn w = List.ofFn ((fun b => opsC.getD b (0, 0)) ∘ W.position o)
      rw [← List.map_ofFn, ← W.positions o]
      exact heq
    have hnym : (∑ i, (w i).1 • s.view.bases i) = s.view.nym := congrArg Prod.snd he
    have hsigned : s.view.nym = ∑ i, m (W.messageIndex o i) • s.view.bases i := by
      rw [← hnym]
      apply Finset.sum_congr rfl
      intro i _
      rw [heq']
      exact congrArg (fun a : F => a • s.view.bases i) (coreMessageAt hfst (W.indexAt o i))
    have hpoly := hsigned.trans (weighted_sum_eq_polynomial s.view _)
    change s.nym = polynomialValue (scope.scopeScalar s.params) (fun i => m (W.messageIndex o i)) •
      scope.scopePoint s.params at hpoly
    exact ⟨hpoly, (W.nymMatches o hok).trans (congrArg W.pointOctets hpoly)⟩

/-- The S2 extraction loss with the PM-TOP projection in the successful event. -/
theorem pmS2SignedNym (X : PairSocket F G L (n + 1) S I) (h : PairMatch X)
    (W : EncodedWiring X) (d ell : ℕ) (hell : 1 ≤ ell)
    (hslot : ∀ i, i ≠ pmIndex n → (X.slot i).Bound ∧ (X.slot i).ell ≤ ell)
    (hrest : ∀ p : Fin (n + 1), p ≠ 0 →
      PairSound (S.fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p))
    (hd : HashMult S d) (hcore : X.CoreSound) (hwired : X.Wired)
    (key : I.K) (Pv : OracleComp (ProverSpec H F) Out) (q : ℕ)
    (hq : IsQueryBoundP Pv (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ F) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S Pv}[b = true] -
      (d * (q + (n + 1 + 1)) * ell : ℝ≥0∞) / Fintype.card F ≤
    Pr{let r ← socketExtractor S (fun i => (X.slot i).compat) Pv q}[∃ o π₂,
      r.1 = some (o, π₂) ∧ S.ok o = true ∧
      (X.pkOf (S.stmt 0 o) = I.pk key → X.JointConclusion key o π₂ ∧ SignedNym X W o π₂)] := by
  have hs := socketExtraction S X.slot d ell hd (slotBounds X h ell hell hslot) Pv q hq
  refine le_trans (by push_cast at hs ⊢; exact hs) (prEvent_mono _ _ _ fun r hr => ?_)
  obtain ⟨o, π₂, hr, hok, hpairs⟩ := hr
  exact ⟨o, π₂, hr, hok, fun hpk => ⟨
    jointMeaning X hcore (plugSound X h hrest) hwired key o π₂ hok hpk hpairs,
    signedNym_of_pairs X h W hcore hwired key o π₂ hok hpk hpairs⟩⟩

open Classical in
omit [AddCommGroup G] [Field F] [DecidableEq F] [Fintype F] [SampleableType F] [Inhabited F] in
/-- The nonce component of `EnvContext` is transmitted directly by PM-7.
    A concrete verifier matches its predicate at the pseudonym slot to that
    component. The pseudonym slot contributes just one candidate nonce. -/
theorem nonceBound [Fintype Nonce]
    (binds : (i : Fin (n + 1 + 1)) →
      WithPseudonym StB (ScopedStatement F G k Nonce scope) StR i → Nonce → Prop)
    (ν : Fin (n + 1 + 1) → ℕ) (hone : 1 ≤ ν (pmIndex n))
    (hpm : ∀ s nonce, binds (pmIndex n) s nonce ↔ s.nonce = nonce)
    (hrest : ∀ i, i ≠ pmIndex n → ∀ s,
      (Finset.univ.filter fun nonce => binds i s nonce).card ≤ ν i) : NonceBound binds ν := by
  classical
  intro i s
  by_cases hi : i = pmIndex n
  · subst i
    have he : (Finset.univ.filter fun nonce => binds (pmIndex n) s nonce) = {s.nonce} := by
      ext nonce
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (hpm s nonce).trans eq_comm
    rw [he, Finset.card_singleton]
    exact hone
  · exact hrest i hi s

variable {Msg : Type}

omit [Fintype F] [DecidableEq H] [SampleableType F] [Inhabited F] in
/-- Issuance matching. PM-1 supplies the nonzero scalar check for the
    designated issuer-known seed positions. The rest of the issuer's contracts
    are parameterized. -/
theorem issLink (X : PairSocket F G L (n + 1) S I) (h : PairMatch X) (W : EncodedWiring X)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (hpm : ∀ M o i, issOK M → enc (M (W.messageIndex o i)) ≠ 0)
    (hrest : ∀ M o (p : Fin (n + 1)), p ≠ 0 → issOK M →
      (X.meaning p).iss (S.stmt p.succ o)
        ((X.wire p o).filterMap fun b => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j))) :
    IssLink X enc issOK := by
  intro M o p hM
  by_cases hp : p = 0
  · subst p
    let f := fun (b : ℕ) => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j)
    have he : (X.wire 0 o).filterMap f = List.ofFn (fun i => enc (M (W.messageIndex o i))) := by
      calc
        (X.wire 0 o).filterMap f = (X.wire 0 o).map (fun b => (f b).getD 0) := by
          rw [← List.filterMap_eq_map]
          apply List.filterMap_congr
          intro b hb
          rw [W.positions o] at hb
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
          simp [f, W.indexAt]
        _ = List.ofFn (fun i => enc (M (W.messageIndex o i))) := by
          rw [W.positions o, List.map_ofFn]
          congr 1
          funext i
          simp [f, W.indexAt]
    change (X.meaning 0).iss (S.stmt (pmIndex n) o) ((X.wire 0 o).filterMap f)
    rw [h.meaning, he]
    change (List.ofFn (fun i => enc (M (W.messageIndex o i)))).length = k ∧
      ∀ x ∈ List.ofFn (fun i => enc (M (W.messageIndex o i))), x ≠ 0
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hpm M o i hM
  · exact hrest M o p hp hM

variable [SampleableType Nonce]

theorem noPseudonymBreak (X : PairSocket F G L (n + 1) S I) (h : PairMatch X)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H F F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    adv (brkExp X 0 (rBrk X enc issOK A q₂ 0)) = 0 := by
  have hempty : IsEmpty (X.meaning 0).Brk := by
    rw [h.meaning]
    change IsEmpty Empty
    infer_instance
  rw [adv_brk]
  exact (prEvent_congr _ _ _ fun _ => ⟨fun ⟨_, b, _⟩ => hempty.false b, False.elim⟩).trans
    (prEvent_false _)

open Classical in
/-- Unforgeability in the socket's two-phase game. The pseudonym adds its
    contribution to the nonce and extraction losses, and no separate plugin
    failure term. The issuer, disclosures and signature-domain hypotheses
    are those of the generic security game. -/
theorem pmUnforge [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg]
    (X : PairSocket F G L (n + 1) S I) (h : PairMatch X)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (n + 1 + 1)) →
      WithPseudonym StB (ScopedStatement F G k Nonce scope) StR i → Nonce → Prop)
    (ν : Fin (n + 1 + 1) → ℕ) (disclosed : Out → List (Fin L × Msg)) (d ell : ℕ)
    (hell : 1 ≤ ell)
    (hslot : ∀ i, i ≠ pmIndex n → (X.slot i).Bound ∧ (X.slot i).ell ≤ ell)
    (hrest : ∀ p : Fin (n + 1), p ≠ 0 →
      PairSound (S.fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p))
    (hd : HashMult S d) (hcore : X.CoreSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (W : EncodedWiring X)
    (hseed : ∀ M o i, issOK M → enc (M (W.messageIndex o i)) ≠ 0)
    (hissRest : ∀ M o (p : Fin (n + 1)), p ≠ 0 → issOK M →
      (X.meaning p).iss (S.stmt p.succ o)
        ((X.wire p o).filterMap fun b => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j)))
    (hone : 1 ≤ ν (pmIndex n)) (hpm : ∀ s nonce, binds (pmIndex n) s nonce ↔ s.nonce = nonce)
    (hnrest : ∀ i, i ≠ pmIndex n → ∀ s,
      (Finset.univ.filter fun nonce => binds i s nonce).card ≤ ν i)
    (A : UnfAdv H F F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st nonce, IsQueryBoundP (A.phase2 st nonce) (· matches .inr _) q₂) :
    adv (unforgeExp X enc issOK binds disclosed A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
      (d * (q₂ + (n + 1 + 1)) * ell : ℝ≥0∞) / Fintype.card F +
      adv (forgeExp I X.sg (rForge (Nonce := Nonce) X enc issOK A q₂)) +
      adv (keyExp I (rKey (Nonce := Nonce) X enc issOK A q₂)) +
      adv (relExp (allGens X.sg X.pg) (rRel (Nonce := Nonce) X enc issOK A q₂)) +
      adv (collExp enc (rColl (Nonce := Nonce) X enc issOK disclosed A q₂)) +
      ∑ p : Fin n, adv (brkExp X p.succ (rBrk (Nonce := Nonce) X enc issOK A q₂ p.succ)) := by
  classical
  have hU := Socket.unforge X enc issOK binds ν disclosed d ell hd (slotBounds X h ell hell hslot)
    hcore (plugSound X h hrest) hwired hdisc hdom (issLink X h W enc issOK hseed hissRest)
    (nonceBound binds ν hone hpm hnrest)
    A q₁ q₂ hq₁ hq₂
  simpa only [Nat.cast_add, Nat.cast_one, Fin.sum_univ_succ,
    noPseudonymBreak X h enc issOK A q₂, zero_add] using hU

end pair

section honest

variable [SampleableType (Openings F k)] [DecidableEq F] [SampleableType F]
variable {H : Type} [DecidableEq H]

noncomputable def scopedValidB (pg : PedGens G) (s : ScopedStatement F G k Nonce scope) (w : Openings F k) : Bool :=
  validB pg s.view w

noncomputable def scopedEntry (pg : PedGens G) :
    EntryProver (ScopedStatement F G k Nonce scope) (Openings F k) (First G k) (Openings F k)
      F (Openings F k) (Proof F k) (scopedValidB pg) where
  ids := {
    commit := fun s => (entry pg).ids.commit s.view
    respond := fun s => (entry pg).ids.respond s.view
    verify := fun s => (entry pg).ids.verify s.view }
  tries := (entry (F := F) (k := k) pg).tries
  toProof := (entry (F := F) (k := k) pg).toProof

omit [DecidableEq F] [SampleableType F] [DecidableEq H] in
private theorem scopedProve_eq (pg : PedGens G) (hashIn : ScopedStatement F G k Nonce scope → First G k → H)
    (s : ScopedStatement F G k Nonce scope) (w : Openings F k) :
    (scopedEntry (F := F) (k := k) pg).prove hashIn s w = (entry pg).prove (fun _ => hashIn s) s.view w := rfl

omit [SampleableType F] [DecidableEq H] in
theorem scopedComplete [Fintype F] (pg : PedGens G) (hashIn : ScopedStatement F G k Nonce scope → First G k → H) :
    ProverComplete (scopedFS pg) hashIn (fun s (w : Openings F k) => ValidWitness pg s.view w) ((scopedEntry (F := F) (k := k) pg).prove hashIn) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro s w hw f
  rw [scopedProve_eq]
  exact entry_complete pg (fun _ => hashIn s) s.view w hw f

omit [DecidableEq F] in
theorem scopedPrivate (pg : PedGens G) (hashIn : ScopedStatement F G k Nonce scope → First G k → H) :
    PrivPerfect (fun s (w : Openings F k) => ValidWitness pg s.view w) ((scopedEntry (F := F) (k := k) pg).prove hashIn) := by
  intro s w w' hw hw' σ
  rw [scopedProve_eq, scopedProve_eq]
  exact entry_private pg (fun _ => hashIn s) s.view w w'
    ((validB_iff pg s.view w).2 hw) ((validB_iff pg s.view w').2 hw') σ

omit [DecidableEq F] in
theorem scopedHonestSimulated (pg : PedGens G) (s : ScopedStatement F G k Nonce scope)
    (w : Openings F k) (hw : ValidWitness pg s.view w) :
    (scopedEntry (F := F) (k := k) pg).ids.honestExecution s w =ᵈ simulateTranscript (F := F) pg s.view :=
  honest_simulated pg s.view w hw

variable {n : ℕ} {StB PfB CmB : Type} {StR PfR CmR : Fin n → Type} {Out : Type}
  {S : StarSetting (n + 1 + 1)
    (WithPseudonym StB (ScopedStatement F G k Nonce scope) StR)
    (WithPseudonym PfB (Proof F k) PfR)
    (WithPseudonym CmB (First G k) CmR) H F Out}

/-- The honest witness/prover representations of the designated slot.
    Other slots remain the caller's honest implementation. -/
structure HonestMatch (h : Honest S) (pg : PedGens G) : Prop where
  wit : h.Wit (pmIndex n) = Openings F k
  rel : HEq (h.rel (pmIndex n)) (fun (s : ScopedStatement F G k Nonce scope) (w : Openings F k) => ValidWitness pg s.view w)
  prover : HEq (h.prover (pmIndex n)) ((scopedEntry (F := F) (k := k) pg).prove (S.hashIn (pmIndex n)))

private theorem transportHonestTraits [Fintype F] (pg : PedGens G)
    (hashIn : ScopedStatement F G k Nonce scope → First G k → H) {W : Type}
    {rel : ScopedStatement F G k Nonce scope → W → Prop}
    {pr : Prover H F (ScopedStatement F G k Nonce scope) W (Proof F k)}
    (hw : W = Openings F k)
    (hr : HEq rel (fun (s : ScopedStatement F G k Nonce scope) (w : Openings F k) => ValidWitness pg s.view w))
    (hp : HEq pr ((scopedEntry (F := F) (k := k) pg).prove hashIn)) :
    ProverComplete (scopedFS pg) hashIn rel pr (Fintype.card F : ℝ≥0∞)⁻¹ ∧ PrivPerfect rel pr := by
  cases hw
  rw [heq_iff_eq.mp hr, heq_iff_eq.mp hp]
  exact ⟨scopedComplete pg hashIn, scopedPrivate pg hashIn⟩

/-- One attempt with uniform masks contributes at most `1 / |F|` on admitted inputs. -/
theorem pmS1 [Fintype F] (h : Honest S) (pg : PedGens G) (hPM : HonestMatch h pg)
    (hfs : S.fs (pmIndex n) = scopedFS pg) (δ : Fin (n + 1 + 1) → ℝ≥0∞)
    (hδ : δ (pmIndex n) = (Fintype.card F : ℝ≥0∞)⁻¹)
    (hrest : ∀ i, i ≠ pmIndex n → ProverComplete (S.fs i) (S.hashIn i) (h.rel i) (h.prover i) (δ i)) :
    h.AssembleOK → ∀ (req : h.Req) (cred : h.Cred), h.Valid req cred → ∀ f : H → F,
      1 - ∑ i, δ i ≤ Pr{let r ← simulateQ (fnImpl f) (h.present req cred)}[
        ∃ o, r = some o ∧ S.accepts o (fun i => f (S.hashOf i o)) = true] := by
  intro hasm req cred hv f
  refine Socket.s1 h δ ?_ hasm req cred hv f
  intro i
  by_cases hi : i = pmIndex n
  · subst i
    rw [hfs, hδ]
    exact (transportHonestTraits pg _ hPM.wit hPM.rel hPM.prover).1
  · exact hrest i hi

/-- S3's unlinkability. Admissibility must match the whole public data, including
    the public, verifier-scoped pseudonym. The ideal proof contributes zero in
    that game, whose other participants may be perfect or statistical. -/
theorem pmS3 [Fintype F] (h : Honest S) (pg : PedGens G) (hPM : HonestMatch h pg)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (priv : Fin (n + 1 + 1) → PrivKind) (Qp : ℕ)
    (hpriv : priv (pmIndex n) = .perfect)
    (hrest : ∀ i, i ≠ pmIndex n → (priv i).Holds (h.rel i) (h.prover i)) :
    (∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁) →
    (∀ req c₀ c₁, Adm req c₀ c₁ →
      (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁)) →
    (∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) →
    ∀ (A : UnlAdv H F h.Req h.Cred Out) (q qp : ℕ),
      IsQueryBoundP A.choose (· matches .inr _) q →
      (∀ st, IsQueryBoundP (A.guess st) (· matches .inl (.inr _)) q) →
      (∀ st, IsQueryBoundP (A.guess st) (· matches .inr _) qp) →
      unlinkAdv h Adm A ≤ qp * ∑ i, (priv i).bound (2 * q + qp * Qp) := by
  intro hval hhid hQ A q qp hch hgR hgP
  refine Socket.s3 h Adm priv Qp ?_ hval hhid hQ A q qp hch ?_ ?_
  rotate_left
  · intro st
    exact (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hgR st)
  · intro st
    exact (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hgP st)
  intro i
  by_cases hi : i = pmIndex n
  · subst i
    rw [hpriv]
    exact (transportHonestTraits pg _ hPM.wit hPM.rel hPM.prover).2
  · exact hrest i hi


open MeasureTheory

/-- The distinguished simulator is independent of the issuer key and reads
    only the decoded public statement, which includes the nym. -/
structure ZKMatch {h : Honest S} (Z : ZKSetup h) (pg : PedGens G) : Prop where
  state : Z.St (pmIndex n) = Openings F k
  response : Z.Resp (pmIndex n) = Openings F k
  rel : HEq (Z.relB (pmIndex n)) (scopedValidB (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg)
  entry : HEq (Z.ep (pmIndex n)) (scopedEntry (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg)
  simulator : ∀ key, HEq (Z.sim (pmIndex n) key)
    (fun s : ScopedStatement F G k Nonce scope => simulateTranscript (F := F) pg s.view)

omit [DecidableEq F] [SampleableType F] [DecidableEq H] in
private theorem transportZKProver (pg : PedGens G)
    (hashIn : ScopedStatement F G k Nonce scope → First G k → H) {W St Resp : Type}
    {rel : ScopedStatement F G k Nonce scope → W → Prop}
    {relB : ScopedStatement F G k Nonce scope → W → Bool}
    {pr : Prover H F (ScopedStatement F G k Nonce scope) W (Proof F k)}
    {ep : EntryProver (ScopedStatement F G k Nonce scope) W (First G k) St F Resp (Proof F k) relB}
    (hw : W = Openings F k) (hst : St = Openings F k) (hz : Resp = Openings F k)
    (hr : HEq rel (fun (s : ScopedStatement F G k Nonce scope) (w : Openings F k) => ValidWitness pg s.view w))
    (hrb : HEq relB (scopedValidB (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg))
    (hp : HEq pr ((scopedEntry (F := F) (k := k) pg).prove hashIn)) (he : HEq ep (scopedEntry (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg)) :
    pr = ep.prove hashIn ∧ ∀ s w, rel s w ↔ relB s w = true := by
  cases hw
  cases hst
  cases hz
  have hrbe : relB = scopedValidB pg := heq_iff_eq.mp hrb
  subst relB
  rw [heq_iff_eq.mp hp, heq_iff_eq.mp he, heq_iff_eq.mp hr]
  exact ⟨rfl, fun s w => (validB_iff pg s.view w).symm⟩

variable [Fintype F]

omit [DecidableEq F] [SampleableType F] in
private theorem transportZKCommit (pg : PedGens G) (hk : 0 < k) (hY1 : pg.Y1 ≠ 0)
    {W St Resp : Type} {relB : ScopedStatement F G k Nonce scope → W → Bool}
    {ep : EntryProver (ScopedStatement F G k Nonce scope) W (First G k) St F Resp (Proof F k) relB}
    (hw : W = Openings F k) (hst : St = Openings F k) (hz : Resp = Openings F k)
    (hr : HEq relB (scopedValidB (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg))
    (he : HEq ep (scopedEntry (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg)) :
    CommitPredictable ep (Fintype.card F : ℝ≥0∞)⁻¹ := by
  cases hw
  cases hst
  cases hz
  have hrbe : relB = scopedValidB pg := heq_iff_eq.mp hr
  subst relB
  rw [heq_iff_eq.mp he]
  intro s w a₀ hvalid
  exact entry_predictable (F := F) pg hk hY1 s.view w a₀ hvalid

omit [DecidableEq F] in
private theorem transportZKTraits (pg : PedGens G) (hk : 0 < k) (hY1 : pg.Y1 ≠ 0)
    {W St Resp : Type} {relB : ScopedStatement F G k Nonce scope → W → Bool}
    {ep : EntryProver (ScopedStatement F G k Nonce scope) W (First G k) St F Resp (Proof F k) relB}
    {sim : ScopedStatement F G k Nonce scope → ProbComp (Option (First G k × F × Resp))}
    (hw : W = Openings F k) (hst : St = Openings F k) (hz : Resp = Openings F k)
    (hr : HEq relB (scopedValidB (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg))
    (he : HEq ep (scopedEntry (F := F) (k := k) (Nonce := Nonce) (scope := scope) pg))
    (hs : HEq sim (fun s : ScopedStatement F G k Nonce scope => simulateTranscript (F := F) pg s.view)) :
    (∀ s w, relB s w = true →
      letI : MeasurableSpace (Option (First G k × F × Resp)) := ⊤
      measureETVDist (ep.ids.honestExecution s w) (sim s) ≤ 0) ∧
    (∀ s a₀, Pr{let r ← sim s}[(r.map Prod.fst) = some a₀] ≤ (Fintype.card F : ℝ≥0∞)⁻¹) := by
  cases hw
  cases hst
  cases hz
  have hrbe : relB = scopedValidB pg := heq_iff_eq.mp hr
  subst relB
  rw [heq_iff_eq.mp he, heq_iff_eq.mp hs]
  refine ⟨?_, fun s a₀ => simulateTranscript_predictable (F := F) pg s.view hk hY1 a₀⟩
  · intro s w hvalid
    let : MeasurableSpace (Option (First G k × F × Openings F k)) := ⊤
    change measureETVDist ((scopedEntry (F := F) (k := k) pg).ids.honestExecution s w)
      (simulateTranscript (F := F) pg s.view) ≤ 0
    rw [measureETVDist_congr (scopedHonestSimulated pg s w ((validB_iff pg s.view w).1 hvalid))
      EvalDistEq.rfl, measureETVDist_self]

omit [DecidableEq F] in
/-- S3′ with the pseudonym transcript simulator, zero HVZK distance and a
    `1 / |F|` first-message bound for the ideal masks. The issuer and simulation
    of the shared public data are the generic S3′ premises. -/
theorem pmS3Prime (h : Honest S) (Z : ZKSetup h) (pg : PedGens G)
    (hPM : HonestMatch h pg) (hZ : ZKMatch Z pg) (hk : 0 < k) (hY1 : pg.Y1 ≠ 0)
    (ζ β : Fin (n + 1 + 1) → ℝ≥0∞) (Qp : ℕ)
    (hζ : ζ (pmIndex n) = 0) (hβ : β (pmIndex n) = (Fintype.card F : ℝ≥0∞)⁻¹)
    (hprovRest : ∀ i, i ≠ pmIndex n → h.prover i = (Z.ep i).prove (S.hashIn i))
    (hrelRest : ∀ i, i ≠ pmIndex n → ∀ s w, h.rel i s w ↔ Z.relB i s w = true)
    (hzkRest : ∀ i, i ≠ pmIndex n → ∀ key d req, Z.Adm req d →
      ∀ cred ∈ support (Z.issue key d), ∀ o ∈ support (h.sampleOpn cred),
        letI : MeasurableSpace (Option (WithPseudonym CmB (First G k) CmR i × F × Z.Resp i)) := ⊤
        measureETVDist ((Z.ep i).ids.honestExecution (h.stmt i (h.pub req cred o)) (h.wit i cred o))
          (Z.sim i key (h.stmt i (h.pub req cred o))) ≤ ζ i)
    (hcommitRest : ∀ i, i ≠ pmIndex n → CommitPredictable (Z.ep i) (β i))
    (hsimRest : ∀ i, i ≠ pmIndex n → ∀ key s a₀,
      Pr{let r ← Z.sim i key s}[(r.map Prod.fst) = some a₀] ≤ β i) :
    (∀ key req d, Z.Adm req d → (do
      let cred ← Z.issue key d
      let o ← h.sampleOpn cred
      pure (h.pub req cred o)) =ᵈ Z.simPub key req (Z.pubIn req d)) →
    (∀ key req d, Z.Adm req d → ∀ cred ∈ support (Z.issue key d), h.Valid req cred) →
    (∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) →
    ∀ (A : ZKAdv H F Z.PK h.Req Z.Data Out) (q qp : ℕ),
      (∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q) →
      (∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) →
      (Pr{let b ← Z.zkExp A false}[b = true] - Pr{let b ← Z.zkExp A true}[b = true]) +
      (Pr{let b ← Z.zkExp A true}[b = true] - Pr{let b ← Z.zkExp A false}[b = true]) ≤
      qp * ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + (q + qp * Qp) * β i) := by
  intro hpub hval hQ A q qp hR hP
  obtain ⟨hprovPM, hrelPM⟩ := transportZKProver pg (S.hashIn (pmIndex n))
    hPM.wit hZ.state hZ.response hPM.rel hZ.rel hPM.prover hZ.entry
  have hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i) := by
    intro i
    by_cases hi : i = pmIndex n
    · subst i
      exact hprovPM
    · exact hprovRest i hi
  have hrel : ∀ i s w, h.rel i s w ↔ Z.relB i s w = true := by
    intro i
    by_cases hi : i = pmIndex n
    · subst i
      exact hrelPM
    · exact hrelRest i hi
  have htraits := fun key => transportZKTraits pg hk hY1 hPM.wit hZ.state hZ.response hZ.rel
    hZ.entry (hZ.simulator key)
  refine Socket.s3Prime Z ζ β Qp hprov hrel ?_ ?_ ?_ hpub hval hQ A q qp ?_ ?_
  rotate_left 3
  · intro pk
    exact (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hR pk)
  · intro pk
    exact (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hP pk)
  · intro i key d req hAdm cred hcred o ho
    by_cases hi : i = pmIndex n
    · subst i
      rw [hζ]
      exact (htraits key).1 _ _ ((hrelPM _ _).1 (hval key req d hAdm cred hcred o ho (pmIndex n)))
    · exact hzkRest i hi key d req hAdm cred hcred o ho
  · intro i
    by_cases hi : i = pmIndex n
    · subst i
      rw [hβ]
      exact transportZKCommit pg hk hY1 hPM.wit hZ.state hZ.response hZ.rel hZ.entry
    · exact hcommitRest i hi
  · intro i key
    by_cases hi : i = pmIndex n
    · subst i
      rw [hβ]
      exact (htraits key).2
    · exact hsimRest i hi key

end honest
end Pseudonym
