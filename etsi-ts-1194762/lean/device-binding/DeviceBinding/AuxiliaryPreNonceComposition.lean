-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPreNonceReductions
import DeviceBinding.MultiEnrollmentPreNonce

/-! # Composed enrolled-device bound after pre-nonce issuance

The wrapped experiment draws the issuer key, runs the public pre-issuance
phase against it (`preNonceDraw`, at `Q = secret • p256Generator`), and runs the
registered verification on a uniform public world and BBS seed table. The
acceptance bound averages the BBS replay bound of milestone (b) over the
issuer key, issuance outcome and nonce. Its attribution term is replaced by
the advantages of three explicit adversaries against `forgeExp`, `keyExp` and
`relExp`. The device recovery, SHA collision and `b0` collision events, the
registered search losses and the BBS replay allowance are kept.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot
  AuxiliaryXmd AuxiliaryTrials

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

/-- The joint record: seeds, replay words and joint family, and the search record. -/
abbrev BbsRecord (Out : Type) (limbs reps T U V : Nat) :=
  (SeedTable × (Fin V → BindingDigest) × (World limbs reps × SeedTable →
    PhysicalReport (InnerDigestNative.Observation Out limbs reps) (InnerDigestNative.Observation Out limbs reps))) ×
    SearchRecord (InnerDigestNative.Observation Out limbs reps) limbs reps T U

section Outputs

variable (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
variable (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
variable (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
variable (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) {T U V : Nat}

/-- The local continuation: the joint registered and BBS replay experiment. -/
noncomputable def bbsCont (st : State) (n : Nonce) : ProbComp (BbsRecord Out limbs cfg.reps T U V) :=
  bbsSearch (profile := profile) pg (verifier n) outside secret outsideShake (parsed n)
    (wallet st n (secret • p256Generator)) log T U V

/-- The retained original view of a joint record. -/
def originalOf (r : BbsRecord Out limbs cfg.reps T U V) : Obs := (r.2.2.1.1 r.2.2.1.2).1.1.1

/-- The second BBS proof, computed from the issuer's public key. -/
noncomputable def secondAt (pk : I.PK) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : Option ((verifier n).scalar 0).Proof :=
  bbsSecond pg (verifier n) outside
    (registeredScoreAt (profile := profile) pg (verifier n) GT HT valid pk schemaWidth (encodeNonce n))
    r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1

/-- The forgery adversary's output: the extracted `(m, A, e)`. -/
noncomputable def forgeOutput (pk : I.PK) (_ : State) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : (Fin L → BLSScalar) × G1 × BLSScalar :=
  match secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside pk n r with
  | some b => match bbsExtract pg (verifier n) (originalOf r) b with
    | .sig _ m A e => (m, A, e)
    | .key _ => (0, 0, 0)
    | .genRel _ => (0, 0, 0)
  | none => (0, 0, 0)

/-- The key adversary's output: `-e` from an extracted key return. -/
noncomputable def keyOutput (pk : I.PK) (_ : State) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : BLSScalar :=
  match secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside pk n r with
  | some b => match bbsExtract pg (verifier n) (originalOf r) b with
    | .key e => -e
    | .sig _ _ _ _ => 0
    | .genRel _ => 0
  | none => 0

/-- The relation adversary's output: `[1, dom] ++ m ++ [0, 0]`. -/
noncomputable def relOutput (pk : I.PK) (_ : State) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : List BLSScalar :=
  match secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside pk n r with
  | some b => match bbsExtract pg (verifier n) (originalOf r) b with
    | .genRel m => [1, (verifier n).core.domain (((verifier n).scalar 0).statement (originalOf r).output)] ++
        List.ofFn m ++ [0, 0]
    | .sig _ _ _ _ => []
    | .key _ => []
  | none => []

omit [SampleableType Nonce] in
theorem forgeOutput_wins (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg) (k : I.K)
    (st : State) (n : Nonce) (issued : List (Fin L → BLSScalar)) (r : BbsRecord Out limbs cfg.reps T U V)
    (b : ((verifier n).scalar 0).Proof)
    (hb : secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside (I.pk k) n r = some b)
    (hu : UnissuedBbsSignature pg (verifier n) k issued (originalOf r) b) :
    let o := forgeOutput (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside
      (I.pk k) st n r
    SigEq sg (I.dom (I.pk k)) (I.sk k) o.1 o.2.1 o.2.2 ∧ o.1 ∉ issued := by
  obtain ⟨ops, m, A, e, hext, hsig, hm⟩ := hu
  dsimp only
  unfold forgeOutput
  rw [hb]
  dsimp only
  rw [hext]
  exact ⟨hsg n ▸ hsig, hm⟩

omit [SampleableType Nonce] in
theorem keyOutput_wins (k : I.K) (st : State) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V)
    (b : ((verifier n).scalar 0).Proof)
    (hb : secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside (I.pk k) n r = some b)
    (hk : IssuerKeyExposure pg (verifier n) k (originalOf r) b) :
    keyOutput (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside (I.pk k) st n r =
      I.sk k := by
  obtain ⟨e, hext, he⟩ := hk
  unfold keyOutput
  rw [hb]
  dsimp only
  rw [hext]
  exact he

omit [SampleableType Nonce] in
theorem relOutput_wins (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg) (k : I.K)
    (st : State) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) (b : ((verifier n).scalar 0).Proof)
    (hb : secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside (I.pk k) n r = some b)
    (hg : GeneratorRelationAt pg (verifier n) (originalOf r) b) :
    IsGenRel (allGens sg pg)
      (relOutput (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth outside (I.pk k) st n r) := by
  obtain ⟨m, hext, hrel⟩ := hg
  unfold relOutput
  rw [hb]
  dsimp only
  rw [hext]
  exact hsg n ▸ hrel

end Outputs

theorem bbsAllowance_ne_top (q h V : Nat) : bbsAllowance q h V ≠ ⊤ := by
  unfold bbsAllowance searchTail
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_⟩
  exact pow_ne_zero _ (by simp)

section Composition

variable (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
variable (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
variable (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)

/-- A kept record of the registered search in the joint experiment. -/
def bbsKeptAt {T U V : Nat} (k : I.K) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let score := registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
  changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair r.2) = true ∧
    ¬searchMiss fits (bbsOutside outside r.1.1) (scheduledRound profile) r.2.2.1.1 (fun p => score p.1.1)
      (fun p => p.1.1.1.binding) r.2.2.1.2 r.2.2.2

/-- The kept events of the composed bound: device recovery, a selected SHA
collision, or a `b0` collision of two BBS payloads. -/
def bbsMainAt {T U V : Nat} (k : I.K) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let v := verifier n
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let table := bbsOutside outside r.1.1
  let views := selectedViews (T := T) (U := U) fits table (scheduledRound profile) score (fun o => o.binding) r.2
  let second := bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1
  selectedRecovery pg v table GT HT valid views (secret • p256Generator)
      (selectedFromSecond pg v views.original second) ∨
    selectedCollision pg v (scheduledRound profile) (sha table r.2.2.1.2) (parsed n) views ∨
    BbsB0Collision pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1

/-- The full outcome of milestone (b), in its association. -/
def bbsOutcomeAt {T U V : Nat} (k : I.K) (n : Nonce) (issued : List (Fin L → BLSScalar))
    (r : BbsRecord Out limbs cfg.reps T U V) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let v := verifier n
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let table := bbsOutside outside r.1.1
  let views := selectedViews (T := T) (U := U) fits table (scheduledRound profile) score (fun o => o.binding) r.2
  let second := bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1
  selectedRecovery pg v table GT HT valid views (secret • p256Generator)
      (selectedFromSecond pg v views.original second) ∨
    selectedCollision pg v (scheduledRound profile) (sha table r.2.2.1.2) (parsed n) views ∨
    BbsB0Collision pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1 ∨
    IssuanceBreak pg v k issued views.original second

end Composition

private theorem registered_bound_of_preNonceReplay
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    {issuanceLimbs : Nat} (signedIndex : Fin issuanceLimbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (localBound : ∀ k (z : (State × List (Fin L → BLSScalar)) × Nonce),
      z ∈ support (preNonceDraw I k (secret • p256Generator) signedIndex issuedLimbs pre) →
        BbsReplayBound (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth (encodeNonce z.2)
          outside secret outsideShake (wallet z.1.1 z.2 (secret • p256Generator)) (parsed z.2) log
          qH qG ht hx T U hb V (secret • p256Generator) z.1.2) :
    let Q := secret • p256Generator
    let keyed : ProbComp (I.K × ((State × List (Fin L → BLSScalar)) × Nonce)) := do
      let k ← I.keyGen
      let z ← preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)
      pure (k, z)
    let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
      let s ← $ᵗ SeedTable
      let w ← $ᵗ World limbs cfg.reps
      pure (w, s)
    let accept : ProbComp Bool := keyed >>= fun kz =>
      (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
        schemaWidth (encodeNonce kz.2.2)) c) <$>
      (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
        (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
    let e := (Pr{let b ← accept}[b = true]).toReal
    let cont := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside secret
      outsideShake wallet log
    let run := issuanceRun Q signedIndex issuedLimbs pre cont
    let kept := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
      bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
      bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
        t.1 t.2.1.2 t.2.2
    let forger := preNonceAdversary Q signedIndex issuedLimbs pre cont
      (forgeOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let keyer := preNonceAdversary Q signedIndex issuedLimbs pre cont
      (keyOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let relater := preNonceRelation Q signedIndex issuedLimbs pre cont
      (relOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
          adv (relExp (allGens sg pg) relater)).toReal +
        (min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal + e / (2^128 : Nat)) := by
  classical
  intro Q keyed draw accept e cont run kept forger keyer relater cost loss
  let N : ℝ := ((2^128 : Nat) : ℝ)
  let Qc : ℝ := ((qG+1 : Nat) : ℝ)
  let c : ℝ := (min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal
  let Kz := I.K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let full := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
    bbsOutcomeAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
      t.1 t.2.1.2 t.2.1.1.2 t.2.2
  let first := fun kz : Kz =>
    (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
      schemaWidth (encodeNonce kz.2.2)) c) <$>
    (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
      (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
  let second := fun kz : Kz => (fun r => decide (full (kz.1, kz.2, r))) <$> cont kz.2.1.1 kz.2.2
  have minFinite : min 1 loss ≠ ⊤ := lt_top_iff_ne_top.mp ((min_le_left 1 loss).trans_lt (by simp))
  have per : ∀ kz ∈ support keyed, (Pr{let b ← first kz}[b = true]).toReal ^ 2 ≤
      Qc * ((Pr{let b ← second kz}[b = true]).toReal + c + (Pr{let b ← first kz}[b = true]).toReal / N) := by
    intro kz hkz
    obtain ⟨k, _, hk⟩ := (mem_support_bind_iff _ _ _).mp hkz
    obtain ⟨z, hz, hkz'⟩ := (mem_support_bind_iff _ _ _).mp hk
    rw [mem_support_pure_iff] at hkz'
    subst hkz'
    have h := localBound k z hz
    unfold BbsReplayBound at h
    dsimp only at h
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, minFinite⟩) (bbsAllowance_ne_top _ _ _),
      ENNReal.toReal_add (prEvent_ne_top _) minFinite] at h
    simp only [first, second, prEvent_map, decide_eq_true_eq]
    rw [add_assoc _ (min 1 loss).toReal] at h
    exact h
  have mixed := mix_rate_const keyed first second Qc N c per
  have runEq : keyed >>= second = (fun t => decide (full t)) <$> run := by
    simp only [keyed, second, run, issuanceRun, cont, bind_assoc, pure_bind, map_bind, map_pure]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  have fullProb : Pr{let b ← keyed >>= second}[b = true] = Pr{let t ← run}[full t] := by
    rw [runEq, prEvent_map]
    simp only [decide_eq_true_eq]
  let unissued := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    ∃ b, secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth
      outside (I.pk t.1) t.2.1.2 t.2.2 = some b ∧
      UnissuedBbsSignature pg (verifier t.2.1.2) t.1 t.2.1.1.2 (originalOf t.2.2) b
  let exposed := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    ∃ b, secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth
      outside (I.pk t.1) t.2.1.2 t.2.2 = some b ∧ IssuerKeyExposure pg (verifier t.2.1.2) t.1 (originalOf t.2.2) b
  let related := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    ∃ b, secondAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid schemaWidth
      outside (I.pk t.1) t.2.1.2 t.2.2 = some b ∧ GeneratorRelationAt pg (verifier t.2.1.2) (originalOf t.2.2) b
  have splitFull : Pr{let t ← run}[full t] ≤
      Pr{let t ← run}[kept t] + (Pr{let t ← run}[unissued t] + (Pr{let t ← run}[exposed t] + Pr{let t ← run}[related t])) := by
    refine (prEvent_mono run _ (fun t => kept t ∨ unissued t ∨ exposed t ∨ related t) ?_).trans ?_
    · rintro t ⟨good, outcome⟩
      rcases outcome with recovered | collision | b0 | ⟨b, hb, u | x | g⟩
      · exact Or.inl ⟨good, Or.inl recovered⟩
      · exact Or.inl ⟨good, Or.inr (Or.inl collision)⟩
      · exact Or.inl ⟨good, Or.inr (Or.inr b0)⟩
      · exact Or.inr (Or.inl ⟨b, hb, u⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨b, hb, x⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b, hb, g⟩))
    · refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
      refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
      exact prEvent_or_le _ _ _
  have forgeBound : Pr{let t ← run}[unissued t] ≤ adv (forgeExp I sg forger) := by
    rw [adv_forge_preNonce]
    apply prEvent_mono
    rintro t ⟨b, hb, hu⟩
    exact forgeOutput_wins (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside sg hsg
      t.1 t.2.1.1.1 t.2.1.2 t.2.1.1.2 t.2.2 b hb hu
  have keyBound : Pr{let t ← run}[exposed t] ≤ adv (keyExp I keyer) := by
    rw [adv_key_preNonce]
    apply prEvent_mono
    rintro t ⟨b, hb, hk⟩
    exact keyOutput_wins (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside
      t.1 t.2.1.1.1 t.2.1.2 t.2.2 b hb hk
  have relBound : Pr{let t ← run}[related t] ≤ adv (relExp (allGens sg pg) relater) := by
    rw [adv_rel_preNonce]
    apply prEvent_mono
    rintro t ⟨b, hb, hg⟩
    exact relOutput_wins (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside sg hsg
      t.1 t.2.1.1.1 t.2.1.2 t.2.2 b hb hg
  have total : Pr{let t ← run}[full t] ≤ Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) +
      adv (keyExp I keyer) + adv (relExp (allGens sg pg) relater) := by
    refine splitFull.trans (le_of_le_of_eq (add_le_add le_rfl (add_le_add forgeBound (add_le_add keyBound relBound))) ?_)
    ring
  have finite : Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
      adv (relExp (allGens sg pg) relater) ≠ ⊤ := by
    simp only [adv, ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩, prEvent_ne_top _⟩
  have real := ENNReal.toReal_mono finite total
  rw [fullProb] at mixed
  change e ^ 2 ≤ Qc * ((Pr{let t ← run}[full t]).toReal + c + e / N) at mixed
  calc
    e ^ 2 ≤ Qc * ((Pr{let t ← run}[full t]).toReal + c + e / N) := mixed
    _ ≤ Qc * ((Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
          adv (relExp (allGens sg pg) relater)).toReal + c + e / N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by simp only [c]; ring

/-- Milestone (c). Acceptance of the wrapped experiment (issuer key, public
pre-issuance against it, nonce, uniform public world and BBS seed table) is
bounded by the kept device recovery, SHA collision and `b0` collision events,
the advantages of three explicit adversaries against `forgeExp`, `keyExp` and
`relExp`, the registered search losses and the BBS replay allowance. The
forgery and key adversaries query the issuer only in the issuance phase. -/
theorem enrolled_registered_bound_of_preNonceIssuance
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ k n (o : Obs × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let Q := secret • p256Generator
    let keyed : ProbComp (I.K × ((State × List (Fin L → BLSScalar)) × Nonce)) := do
      let k ← I.keyGen
      let z ← preNonceDraw I k Q signedIndex enrollment.issuedLimbs pre (Nonce := Nonce)
      pure (k, z)
    let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
      let s ← $ᵗ SeedTable
      let w ← $ᵗ World limbs cfg.reps
      pure (w, s)
    let accept : ProbComp Bool := keyed >>= fun kz =>
      (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
        schemaWidth (encodeNonce kz.2.2)) c) <$>
      (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
        (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
    let e := (Pr{let b ← accept}[b = true]).toReal
    let cont := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside secret
      outsideShake wallet log
    let run := issuanceRun Q signedIndex enrollment.issuedLimbs pre cont
    let kept := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
      bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
      bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
        t.1 t.2.1.2 t.2.2
    let forger := preNonceAdversary Q signedIndex enrollment.issuedLimbs pre cont
      (forgeOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let keyer := preNonceAdversary Q signedIndex enrollment.issuedLimbs pre cont
      (keyOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let relater := preNonceRelation Q signedIndex enrollment.issuedLimbs pre cont
      (relOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
          adv (relExp (allGens sg pg) relater)).toReal +
        (min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal + e / (2^128 : Nat)) :=
  registered_bound_of_preNonceReplay (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    outside secret outsideShake signedIndex enrollment.issuedLimbs pre wallet log qH qG ht hx T U hb V sg hsg
    (fun k z hz => enrolled_registered_bound_of_bbsReplay_preNonce (profile := profile) pg verifier parsed encodeNonce
      indexFits GT HT valid k schemaWidth outside secret outsideShake enrollment signedIndex pre wallet log qH qG
      shaBudget shakeBudget ht hx T U hb V domOK coreDecoded (positions k) (framed k) z hz)

/-- The selected original presentation is bounded after genuine pre-nonce
    issuance for any enrollment in a common registry. The original verifier
    checks the target selector at its reserved signed position, and the same
    issuer key signs every admitted vector. The forgery game uses the full
    successful log, including vectors signed for other enrollments. -/
theorem multiEnrollment_registered_bound {Id : Type}
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (target : Id)
    (separates : registry.Separates target) (publicKey : registry.publicKey target = secret • p256Generator)
    (pre : MultiEnrollmentPreNonce.Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = registry.deviceIndex j)
    (checkedSelector : ∀ n o, let v := verifier n
      v.ok o = true → (registry.selectorIndex, registry.selector target) ∈
        v.core.disclosed ((v.scalar 0).statement o))
    (framed : ∀ k n (o : Obs × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let Q := secret • p256Generator
    let allIndices : Fin 0 → Fin L := Fin.elim0
    let routed := fun pk (_ : P256Point) =>
      Prod.fst <$> MultiEnrollmentPreNonce.route registry (I.dom pk) (pre pk registry.publicKey) []
    let keyed : ProbComp (I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce)) := do
      let k ← I.keyGen
      let z ← MultiEnrollmentPreNonce.preNonceDraw registry I k pre (Nonce := Nonce)
      pure (k, z)
    let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
      let s ← $ᵗ SeedTable
      let w ← $ᵗ World limbs cfg.reps
      pure (w, s)
    let accept : ProbComp Bool := keyed >>= fun kz =>
      (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
        schemaWidth (encodeNonce kz.2.2)) c) <$>
      (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
        (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
    let e := (Pr{let b ← accept}[b = true]).toReal
    let cont := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside secret
      outsideShake wallet log
    let run : ProbComp (I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) ×
        BbsRecord Out limbs cfg.reps T U V) := keyed >>= fun kz => do
      let r ← cont kz.2.1.1 kz.2.2
      pure (kz.1, kz.2, r)
    let kept := fun t : I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
      bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
      bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
        t.1 t.2.1.2 t.2.2
    let forger := preNonceAdversary Q allIndices [] routed cont
      (forgeOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let keyer := preNonceAdversary Q allIndices [] routed cont
      (keyOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let relater := preNonceRelation Q allIndices [] routed cont
      (relOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((Pr{let t ← run}[kept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
          adv (relExp (allGens sg pg) relater)).toReal +
        (min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal + e / (2^128 : Nat)) := by
  classical
  intro Q allIndices routed keyed draw accept e cont run kept forger keyer relater cost loss
  let flatten := fun z : (State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce =>
    ((z.1.1, MultiEnrollmentPreNonce.messagesLog registry z.1.2), z.2)
  have drawLaw (k : I.K) : preNonceDraw I k Q allIndices [] routed (Nonce := Nonce) =
      flatten <$> MultiEnrollmentPreNonce.preNonceDraw registry I k pre :=
    (MultiEnrollmentPreNonce.preNonceDraw_flatten_eq_standard registry I k Q pre (Nonce := Nonce)).symm
  have fixed (k : I.K) (z : (State × List (Fin L → BLSScalar)) × Nonce)
      (hz : z ∈ support (preNonceDraw I k Q allIndices [] routed)) :
      BbsReplayBound (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth (encodeNonce z.2)
        outside secret outsideShake (wallet z.1.1 z.2 Q) (parsed z.2) log
        qH qG ht hx T U hb V Q z.1.2 := by
    rw [drawLaw, support_map] at hz
    obtain ⟨selected, _, rfl⟩ := hz
    let v := verifier selected.2
    have policy : ∀ o, v.ok o = true →
        ∀ m ∈ MultiEnrollmentPreNonce.messagesLog registry selected.1.2,
          (∀ jv ∈ v.core.disclosed ((v.scalar 0).statement o), m jv.1 = jv.2) →
          matchesIssuedDeviceValues registry.deviceIndex (registry.enrollment target).issuedLimbs m = true := by
      intro o ho m hm agrees
      obtain ⟨entry, _, rfl⟩ := (MultiEnrollmentPreNonce.mem_messagesLog registry selected.1.2 m).mp hm
      have hs := agrees _ (checkedSelector selected.2 o ho)
      exact decide_eq_true (entry.limbs_of_signed_selector separates hs)
    have bound := enrolled_registered_bound_of_bbsReplay_on_disclosures (profile := profile) pg v
      indexFits GT HT valid k schemaWidth (encodeNonce selected.2) outside secret outsideShake
      (wallet selected.1.1 selected.2 Q) (parsed selected.2) log qH qG
      (shaBudget selected.1.1 selected.2) (shakeBudget selected.1.1 selected.2)
      ht hx T U hb V (registry.publicKey target) (registry.enrollment target)
      (MultiEnrollmentPreNonce.messagesLog registry selected.1.2) registry.deviceIndex policy
      (domOK selected.2) (coreDecoded selected.2) (positions k selected.2) (framed k selected.2)
    simpa only [publicKey] using bound
  have bound := registered_bound_of_preNonceReplay (profile := profile) pg verifier parsed encodeNonce GT HT valid
    schemaWidth outside secret outsideShake allIndices [] routed wallet log qH qG ht hx T U hb V sg hsg fixed
  let flatKeyed : ProbComp (I.K × ((State × List (Fin L → BLSScalar)) × Nonce)) := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q allIndices [] routed (Nonce := Nonce)
    pure (k, z)
  let project := fun kz : I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) =>
    (kz.1, flatten kz.2)
  have flatLaw : flatKeyed = project <$> keyed := by
    simp only [flatKeyed, keyed, drawLaw, bind_map_left, map_bind, map_pure, project]
  let flatAccept := fun kz : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) =>
    (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
      schemaWidth (encodeNonce kz.2.2)) c) <$>
    (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
      (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
  have acceptLaw : flatKeyed >>= flatAccept = accept := by
    rw [flatLaw, bind_map_left]
  let flatRun := issuanceRun Q allIndices [] routed cont
  let projectRecord := fun t : I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) ×
      BbsRecord Out limbs cfg.reps T U V => (t.1, flatten t.2.1, t.2.2)
  have runLaw : flatRun = projectRecord <$> run := by
    simp only [flatRun, issuanceRun, run, keyed, bind_assoc, pure_bind, drawLaw, bind_map_left,
      map_bind, map_pure, projectRecord]
    rfl
  let flatKept := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) ×
      BbsRecord Out limbs cfg.reps T U V =>
    bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
    bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
      t.1 t.2.1.2 t.2.2
  have keptLaw : Pr{let t ← flatRun}[flatKept t] = Pr{let t ← run}[kept t] := by
    rw [runLaw, prEvent_map]
  change (Pr{let b ← flatKeyed >>= flatAccept}[b = true]).toReal^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((Pr{let t ← flatRun}[flatKept t] + adv (forgeExp I sg forger) + adv (keyExp I keyer) +
          adv (relExp (allGens sg pg) relater)).toReal + (min 1 loss).toReal +
        (bbsAllowance (cost+cost) hb V).toReal + (Pr{let b ← flatKeyed >>= flatAccept}[b = true]).toReal / (2^128 : Nat)) at bound
  rw [acceptLaw, keptLaw] at bound
  exact bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
