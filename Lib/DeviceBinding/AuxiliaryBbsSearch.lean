-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsPair

/-! # The joint registered and BBS replay experiment

`bbsSearch` draws the BBS seed table, the SHAKE sample, one joint private
family, the public world, the registered search coins and `V` BBS replay
words. Its search record has, at each seed table, exactly the law of
`registeredSearch` at `bbsOutside outside s`. Every pass, including every BBS
replay, is an evaluation of the one joint family, so every replay reuses the
private tape, the public world, the SHAKE table, the device secret and the
initial device signing log of the retained original.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot
  AuxiliaryXmd AuxiliaryTrials

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

/-- The joint experiment. The search record is `(x, ((G · s, w), coins))`. -/
noncomputable def bbsSearch (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (log : SigningLog) (T U V : Nat) :
    ProbComp ((SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U) := do
  let s ← $ᵗ SeedTable
  let x ← $ᵗ Sample
  let pass := observePublicPass (profile := profile) pg v parsed P
  let G ← jointOutputs outside secret (joinedShake outsideShake x.1)
    (physicalReportClient pass (registeredChoice outsideShake x pass)) log
  let w ← $ᵗ World limbs cfg.reps
  let coins ← $ᵗ SearchCoins cfg.reps T U
  let ys ← $ᵗ (Fin V → BindingDigest)
  pure ((s, ys, G), (x, ((fun w' => G (w', s), w), coins)))

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- At every seed table the search record has the registered search law. -/
theorem bbsSearch_record (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (log : SigningLog) (T U V : Nat) :
    (fun r => (r.1.1, r.2)) <$> bbsSearch (profile := profile) pg v outside secret outsideShake parsed P log T U V =ᵈ
      (do let s ← $ᵗ SeedTable
          let z ← registeredSearch (profile := profile) pg v (bbsOutside outside s) secret outsideShake parsed P log T U
          pure (s, z)) := by
  unfold bbsSearch registeredSearch searchExperiment enriched
  simp only [map_bind, map_pure, bind_assoc, bind_map_left, pure_bind]
  refine _root_.EvalDistEq.bind_right _ fun s => _root_.EvalDistEq.bind_right _ fun x => ?_
  let pass := observePublicPass (profile := profile) pg v parsed P
  let rest := fun F : Family limbs cfg.reps Obs Obs => (do
    let w ← $ᵗ World limbs cfg.reps
    let coins ← $ᵗ SearchCoins cfg.reps T U
    pure (s, (x, ((F, w), coins))) : ProbComp _)
  have drop : ∀ G : Joint, (do
      let w ← $ᵗ World limbs cfg.reps
      let coins ← $ᵗ SearchCoins cfg.reps T U
      let _ ← $ᵗ (Fin V → BindingDigest)
      pure (s, (x, ((fun w' => G (w', s), w), coins))) : ProbComp _) =ᵈ rest (fun w' => G (w', s)) :=
    fun G => _root_.EvalDistEq.bind_right _ fun w => _root_.EvalDistEq.bind_right _ fun coins =>
      OracleComp.EvalDistEq.bind_const _ _
  refine (_root_.EvalDistEq.bind_right _ drop).trans ?_
  have law := jointOutputs_at (limbs := limbs) (reps := cfg.reps) outside secret (joinedShake outsideShake x.1)
    (physicalReportClient pass (registeredChoice outsideShake x pass)) log s
  have moved := _root_.EvalDistEq.bind_left law rest
  simpa only [bind_map_left] using moved

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Every supported joint record carries a supported registered search record
at its seed table, and a supported joint family. -/
theorem bbsSearch_support (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (log : SigningLog) (T U V : Nat) (r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U)
    (sampled : r ∈ support (bbsSearch (profile := profile) pg v outside secret outsideShake parsed P log T U V)) :
    r.2 ∈ support (registeredSearch (profile := profile) pg v (bbsOutside outside r.1.1) secret outsideShake parsed P log T U) ∧
      (let pass := observePublicPass (profile := profile) pg v parsed P
       r.1.2.2 ∈ support (jointOutputs outside secret (joinedShake outsideShake r.2.1.1)
         (physicalReportClient pass (registeredChoice outsideShake r.2.1 pass)) log)) ∧
      r.2.2.1.1 = fun w' => r.1.2.2 (w', r.1.1) := by
  constructor
  · have law := support_eq_of_evalDistEq (bbsSearch_record (profile := profile) pg v outside secret outsideShake parsed P log T U V)
    rw [support_map] at law
    have member := law ▸ Set.mem_image_of_mem (fun r : (SeedTable × (Fin V → BindingDigest) × Joint) ×
      SearchRecord Obs limbs cfg.reps T U => (r.1.1, r.2)) sampled
    obtain ⟨s, _, rest⟩ := (mem_support_bind_iff _ _ _).mp member
    obtain ⟨z, hz, h⟩ := (mem_support_bind_iff _ _ _).mp rest
    rw [mem_support_pure_iff, Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact hz
  · unfold bbsSearch at sampled
    obtain ⟨s, _, h1⟩ := (mem_support_bind_iff _ _ _).mp sampled
    obtain ⟨x, _, h2⟩ := (mem_support_bind_iff _ _ _).mp h1
    obtain ⟨G, hG, h3⟩ := (mem_support_bind_iff _ _ _).mp h2
    obtain ⟨w, _, h4⟩ := (mem_support_bind_iff _ _ _).mp h3
    obtain ⟨coins, _, h5⟩ := (mem_support_bind_iff _ _ _).mp h4
    obtain ⟨ys, _, h6⟩ := (mem_support_bind_iff _ _ _).mp h5
    rw [mem_support_pure_iff] at h6
    subst h6
    exact ⟨hG, rfl⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A scoring retained original runs out of passing BBS replay words with
probability at most `bbsAllowance (cost+cost) h V`, where `cost` bounds the
SHA charge of one registered pass. Every BBS replay costs one evaluation of
the joint family, with at most `cost+cost` SHA calls. -/
theorem bbsSearch_miss (fits : limbs * cfg.reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (P : OracleComp Client Out) (log : SigningLog) (cost : Nat)
    (spent : PFunctor.FreeM.IsChargeBound (observePublicPass (profile := profile) pg v parsed P) clientShaCharge cost)
    (score : Obs × SigningLog → Bool) (T U V h : Nat) :
    Pr{let r ← bbsSearch (profile := profile) pg v outside secret outsideShake parsed P log T U V}[
      score (r.1.2.2 (r.2.2.1.2, r.1.1)).1.1 = true ∧
        firstPassing (bbsTest pg v outside score r.1.2.2 r.2.2.1.2 r.1.1) r.1.2.1 = none] ≤
      bbsAllowance (cost+cost) h V := by
  classical
  let pass := observePublicPass (profile := profile) pg v parsed P
  let joint := fun x : Sample => jointOutputs (limbs := limbs) (reps := cfg.reps) outside secret
    (joinedShake outsideShake x.1) (physicalReportClient pass (registeredChoice outsideShake x pass)) log
  let event := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    score (r.1.2.2 (r.2.2.1.2, r.1.1)).1.1 = true ∧
      firstPassing (bbsTest pg v outside score r.1.2.2 r.2.2.1.2 r.1.1) r.1.2.1 = none
  let body := fun (x : Sample) (G : Joint) (w : World limbs cfg.reps) (s : SeedTable) => (do
    let coins ← $ᵗ SearchCoins cfg.reps T U
    let ys ← $ᵗ (Fin V → BindingDigest)
    pure ((s, ys, G), (x, ((fun w' => G (w', s), w), coins))) : ProbComp _)
  have reorder : bbsSearch (profile := profile) pg v outside secret outsideShake parsed P log T U V =ᵈ
      (do let x ← $ᵗ Sample
          let G ← joint x
          let w ← $ᵗ World limbs cfg.reps
          let s ← $ᵗ SeedTable
          body x G w s) := by
    unfold bbsSearch
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine _root_.EvalDistEq.bind_right _ fun x => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine _root_.EvalDistEq.bind_right _ fun G => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [reorder.prEvent_eq event]
  apply prEvent_bind_le_of_forall_le
  intro x
  apply prEvent_bind_le_of_forall_le_of_support
  intro G hG
  apply prEvent_bind_le_of_forall_le
  intro w
  let pick := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    (r.1.1, r.1.2.1)
  let miss := fun z : SeedTable × (Fin V → BindingDigest) =>
    score (G (w, z.1)).1.1 = true ∧ firstPassing (bbsTest pg v outside score G w z.1) z.2 = none
  have onSupport : Pr{let r ← (do let s ← $ᵗ SeedTable; body x G w s)}[event r] ≤
      Pr{let r ← (do let s ← $ᵗ SeedTable; body x G w s)}[miss (pick r)] := by
    apply prEvent_mono_of_support
    intro r hr hev
    obtain ⟨s, _, h1⟩ := (mem_support_bind_iff _ _ _).mp hr
    obtain ⟨coins, _, h2⟩ := (mem_support_bind_iff _ _ _).mp h1
    obtain ⟨ys, _, h3⟩ := (mem_support_bind_iff _ _ _).mp h2
    rw [mem_support_pure_iff] at h3
    subst h3
    exact hev
  have law : pick <$> (do let s ← $ᵗ SeedTable; body x G w s) =ᵈ
      (do let s ← $ᵗ SeedTable; let ys ← $ᵗ (Fin V → BindingDigest); pure (s, ys)) := by
    simp only [body, pick, map_bind, map_pure]
    exact _root_.EvalDistEq.bind_right _ fun s => OracleComp.EvalDistEq.bind_const _ _
  have moved : Pr{let r ← (do let s ← $ᵗ SeedTable; body x G w s)}[miss (pick r)] =
      Pr{let z ← (do let s ← $ᵗ SeedTable; let ys ← $ᵗ (Fin V → BindingDigest); pure (s, ys))}[miss z] := by
    rw [← prEvent_map]
    exact law.prEvent_eq miss
  refine onSupport.trans (moved.trans_le ?_)
  exact bbs_search_miss pg v fits outside secret (joinedShake outsideShake x.1)
    (physicalReportClient pass (registeredChoice outsideShake x pass)) log (cost+cost)
    (physicalReportClient_shaBudget pass _ cost cost spent (fun _ => spent)) G hG score w h V

/-- Registered acceptance over the public world and the BBS seed table, with
the attribution term replaced by explicit events: the physical-signature
outcome, the selected SHA collision, a `b0` collision of two BBS payloads,
and the three named BBS breaks on the pair returned by the BBS replay
search. The BBS replay search is charged by `bbsAllowance`. -/
def BbsReplayBound (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG ht hx T U hb V : Nat) (Q : P256Point) (issued : List (Fin L → BLSScalar)) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
  let rounds := scheduledRound profile
  let run := bbsSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U V
  let table := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    bbsOutside outside r.1.1
  let views := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    selectedViews (T := T) (U := U) fits (table r) rounds score (fun o => o.binding) r.2
  let kept := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair r.2) = true ∧
      ¬searchMiss fits (table r) rounds r.2.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) r.2.2.1.2 r.2.2.2
  let second := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1
  let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
  let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
    trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
  let verify := fun ws : World limbs cfg.reps × SeedTable =>
    observedExperiment (profile := profile) pg v secret (sha (bbsOutside outside ws.2) ws.1) outsideShake wallet parsed log
  let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
    let s ← $ᵗ SeedTable
    let w ← $ᵗ World limbs cfg.reps
    pure (w, s)
  let e := (Pr{let c ← draw >>= verify}[firstGood (fun _ => score) c = true]).toReal
  let outcome := fun r => selectedRecovery pg v (table r) GT HT valid (views r) Q
      (selectedFromSecond pg v (views r).original (second r)) ∨
    selectedCollision pg v rounds (sha (table r) r.2.2.1.2) parsed (views r) ∨
    BbsB0Collision pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1 ∨
    IssuanceBreak pg v k issued (views r).original (second r)
  e^2 ≤ ((qG+1 : Nat) : ℝ) *
    ((Pr{let r ← run}[kept r ∧ outcome r] + min 1 loss + bbsAllowance (cost+cost) hb V).toReal +
      e / (2^128 : Nat))

/-- Milestone (b). The BBS pair is extracted from the record retained by the
SHAKE search, by replays of the same private tape that change only the
original's BBS round-one block. Pair-search failure on retained originals is
bounded by `bbsAllowance`, apart from the explicit `b0` collision event. -/
theorem enrolled_registered_bound_of_bbsReplay_on_disclosures (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom)
    (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG : Nat) (shaBudget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge qH)
    (shakeBudget : IsQueryBoundP wallet asksShake qG) (ht hx T U hb V : Nat) (Q : P256Point)
    (enrollment : DeviceEnrollment cfg.bx Q) (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ o, v.ok o = true → ∀ m ∈ issued,
      (∀ jv ∈ v.core.disclosed ((v.scalar 0).statement o), m jv.1 = jv.2) →
      matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ o : Obs × SigningLog, registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    BbsReplayBound (profile := profile) pg v GT HT valid k schemaWidth nonce outside secret outsideShake wallet
      parsed log qH qG ht hx T U hb V Q issued := by
  classical
  unfold BbsReplayBound
  intro fits score rounds run table views kept second cost loss verify draw e outcome
  let root := fun a : Obs × SigningLog => a.1.binding
  let first := firstGood (fun (_ : DigestWords) => score)
  let fork := changedGood root (fun (_ : DigestWords) => score)
  let pass := observePublicPass (profile := profile) pg v parsed wallet
  have spent : PFunctor.FreeM.IsChargeBound pass clientShaCharge cost :=
    shaBudget.bind fun o => registeredObserve_sha_charge (profile := profile) pg v parsed o
  let realFork := Pr{let c ← draw >>= verify}[fork c = true]
  have quadratic : e^2 ≤ ((qG+1 : Nat) : ℝ) * (realFork.toReal + e / (2^128 : Nat)) :=
    mix_pair_success draw verify first fork _ _ fun ws _ =>
      observedPair_acceptance (profile := profile) pg v secret (sha (bbsOutside outside ws.2) ws.1) outsideShake
        wallet qG shakeBudget log GT HT valid k schemaWidth nonce parsed
  -- The joint record has the registered pair law at every seed table.
  have perSeed (s : SeedTable) : recordPair <$> registeredSearch (profile := profile) pg v (bbsOutside outside s)
      secret outsideShake parsed wallet log T U =ᵈ (do let w ← $ᵗ World limbs cfg.reps; verify (w, s)) := by
    have law := (registeredSearch_observed (profile := profile) pg v (bbsOutside outside s) secret outsideShake
      parsed wallet log T U).map Prod.snd
    simpa only [recordPair, verify, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, bind_pure]
      using law
  have marginal : (fun r => recordPair r.2) <$> run =ᵈ draw >>= verify := by
    have law := (bbsSearch_record (profile := profile) pg v outside secret outsideShake parsed wallet log T U V).map
      (fun p => recordPair p.2)
    simp only [Functor.map_map, map_bind, map_pure] at law
    refine law.trans ?_
    simp only [draw, bind_assoc, pure_bind]
    refine _root_.EvalDistEq.bind_right _ fun s => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using perSeed s
  have forkProb : realFork = Pr{let r ← run}[fork (recordPair r.2) = true] := by
    have h := marginal.prEvent_eq (fun c => fork c = true)
    rw [prEvent_map] at h
    exact h.symm
  -- Missing a registered partner is charged by the existing allowance at every seed table.
  let bad := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    score (recordPair r.2).2.1 = true ∧
      searchMiss fits (table r) rounds r.2.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) r.2.2.1.2 r.2.2.2
  have badProb : Pr{let r ← run}[bad r] ≤ loss := by
    let bad' := fun p : SeedTable × SearchRecord Obs limbs cfg.reps T U =>
      score (recordPair p.2).2.1 = true ∧ searchMiss fits (bbsOutside outside p.1) rounds p.2.2.1.1
        (fun q => score q.1.1) (fun q => q.1.1.1.binding) p.2.2.1.2 p.2.2.2
    have eq : Pr{let r ← run}[bad r] = Pr{let p ← (fun r => (r.1.1, r.2)) <$> run}[bad' p] := by
      rw [prEvent_map]
    rw [eq, (bbsSearch_record (profile := profile) pg v outside secret outsideShake parsed wallet log T U V).prEvent_eq]
    apply prEvent_bind_le_of_forall_le
    intro s
    have attach : (registeredSearch (profile := profile) pg v (bbsOutside outside s) secret outsideShake
        parsed wallet log T U >>= fun z => pure (s, z)) = Prod.mk s <$> registeredSearch (profile := profile) pg v
        (bbsOutside outside s) secret outsideShake parsed wallet log T U := (map_eq_bind_pure_comp ..).symm
    rw [attach, prEvent_map]
    exact registered_search_loss (profile := profile) pg v rounds indexFits GT HT valid k schemaWidth nonce
      (bbsOutside outside s) secret outsideShake wallet parsed log qH shaBudget ht hx T U
  -- On every supported record, a kept original gives the outcome or a BBS replay miss.
  let miss := fun r : (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U =>
    score (r.1.2.2 (r.2.2.1.2, r.1.1)).1.1 = true ∧
      firstPassing (bbsTest pg v outside score r.1.2.2 r.2.2.1.2 r.1.1) r.1.2.1 = none
  have pointwise : ∀ r ∈ support run, kept r → (kept r ∧ outcome r) ∨ miss r := by
    intro r sampled good
    obtain ⟨hz, hG, hF⟩ := bbsSearch_support (profile := profile) pg v outside secret outsideShake parsed wallet log
      T U V r sampled
    obtain ⟨changed, found⟩ := good
    have scored : score ((r.2.2.1.1 r.2.2.1.2).1.1) = true := by
      have c := changed
      simp only [changedGood, firstGood, recordPair, Bool.and_eq_true] at c
      exact c.1.1.1
    have origReport : r.2.2.1.1 r.2.2.1.2 = r.1.2.2 (r.2.2.1.2, r.1.1) := congrFun hF _
    have scored' : score (r.1.2.2 (r.2.2.1.2, r.1.1)).1.1 = true := origReport ▸ scored
    have horig : (views r).original = (r.1.2.2 (r.2.2.1.2, r.1.1)).1.1.1 := by
      change (r.2.2.1.1 r.2.2.1.2).1.1.1 = _
      rw [origReport]
    obtain ⟨hok, hpk⟩ := registeredScore_accepts (profile := profile) pg v GT HT valid k schemaWidth nonce _ scored
    let core := selectedFromSecond pg v (views r).original (second r)
    by_cases enrolled : enrolledOpenings pg v (views r).original Q core
    · rcases enrolled_schedule_recovers (profile := profile) pg v indexFits (table r) secret outsideShake parsed
        wallet log GT HT valid k schemaWidth nonce r.2 hz framed changed found Q core enrolled with recovered | collision
      · exact Or.inl ⟨⟨changed, found⟩, Or.inl recovered⟩
      · exact Or.inl ⟨⟨changed, found⟩, Or.inr (Or.inl collision)⟩
    · rcases not_enrolled_split_on_disclosures pg v k Q enrollment issued signedIndex policy domOK coreDecoded positions
        (views r).original (second r) hok hpk enrolled with missing | broken
      · cases hfp : firstPassing (bbsTest pg v outside score r.1.2.2 r.2.2.1.2 r.1.1) r.1.2.1 with
        | none => exact Or.inr ⟨scored', hfp⟩
        | some β =>
          rcases bbs_pair_or_collision (profile := profile) pg v indexFits outside secret outsideShake parsed wallet
            log r.2.1 r.1.2.2 hG GT HT valid k schemaWidth nonce r.2.2.1.2 r.1.1 r.1.2.1 scored' β hfp with pair | coll
          · refine (missing ⟨_, ?_, horig ▸ pair⟩).elim
            change bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1 = _
            simp only [bbsSecond, hfp, Option.map_some]
          · exact Or.inl ⟨⟨changed, found⟩, Or.inr (Or.inr (Or.inl coll))⟩
      · exact Or.inl ⟨⟨changed, found⟩, Or.inr (Or.inr (Or.inr broken))⟩
  have missProb : Pr{let r ← run}[miss r] ≤ bbsAllowance (cost+cost) hb V :=
    bbsSearch_miss (profile := profile) pg v indexFits outside secret outsideShake parsed wallet log cost spent
      score T U V hb
  have split : realFork ≤ Pr{let r ← run}[kept r ∧ outcome r] + min 1 loss + bbsAllowance (cost+cost) hb V := by
    rw [forkProb]
    have step1 : Pr{let r ← run}[fork (recordPair r.2) = true] ≤ Pr{let r ← run}[kept r ∨ bad r] := by
      apply prEvent_mono_of_support
      intro r _ win
      by_cases missed : searchMiss fits (table r) rounds r.2.2.1.1 (fun p => score p.1.1)
          (fun p => p.1.1.1.binding) r.2.2.1.2 r.2.2.2
      · have accepted : score (recordPair r.2).2.1 = true := by
          have c := win
          simp only [fork, changedGood, firstGood, Bool.and_eq_true] at c
          exact c.1.1.1
        exact Or.inr ⟨accepted, missed⟩
      · exact Or.inl ⟨win, missed⟩
    have step2 : Pr{let r ← run}[kept r] ≤ Pr{let r ← run}[(kept r ∧ outcome r) ∨ miss r] := by
      apply prEvent_mono_of_support
      intro r hr good
      exact pointwise r hr good
    calc
      _ ≤ Pr{let r ← run}[kept r ∨ bad r] := step1
      _ ≤ Pr{let r ← run}[kept r] + Pr{let r ← run}[bad r] := prEvent_or_le _ _ _
      _ ≤ (Pr{let r ← run}[kept r ∧ outcome r] + Pr{let r ← run}[miss r]) + min 1 loss :=
          add_le_add (step2.trans (prEvent_or_le _ _ _)) (le_min (prEvent_le_one _) badProb)
      _ ≤ (Pr{let r ← run}[kept r ∧ outcome r] + bbsAllowance (cost+cost) hb V) + min 1 loss :=
          add_le_add (add_le_add le_rfl missProb) le_rfl
      _ = _ := by ring
  have finite : Pr{let r ← run}[kept r ∧ outcome r] + min 1 loss + bbsAllowance (cost+cost) hb V ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _,
      lt_top_iff_ne_top.mp ((min_le_left 1 loss).trans_lt (by simp))⟩, ?_⟩
    unfold bbsAllowance searchTail
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp),
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_⟩
    exact pow_ne_zero _ (by simp)
  exact quadratic.trans (mul_le_mul_of_nonneg_left (add_le_add (ENNReal.toReal_mono finite split) le_rfl)
    (by positivity))

/-- The single-enrollment replay bound specializes the disclosure-local issuance policy. -/
theorem enrolled_registered_bound_of_bbsReplay (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom)
    (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG : Nat) (shaBudget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge qH)
    (shakeBudget : IsQueryBoundP wallet asksShake qG) (ht hx T U hb V : Nat) (Q : P256Point)
    (enrollment : DeviceEnrollment cfg.bx Q) (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ m ∈ issued, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ o : Obs × SigningLog, registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    BbsReplayBound (profile := profile) pg v GT HT valid k schemaWidth nonce outside secret outsideShake wallet
      parsed log qH qG ht hx T U hb V Q issued :=
  enrolled_registered_bound_of_bbsReplay_on_disclosures (profile := profile) pg v indexFits GT HT valid k schemaWidth nonce
    outside secret outsideShake wallet parsed log qH qG shaBudget shakeBudget ht hx T U hb V Q enrollment
    issued signedIndex (fun _ _ m hm _ => policy m hm) domOK coreDecoded positions framed

/-- Milestone (b) after the pre-nonce draw: for every issuance state, BBS
issuance log and nonce returned by `preNonceDraw` at `Q = secret • p256Generator`,
the nonce-selected verifier and the wallet continuation satisfy the BBS
replay bound. The BBS issuance log is the drawn log; the device signing log
`log` is separate. -/
theorem enrolled_registered_bound_of_bbsReplay_preNonce {State Nonce : Type} [SampleableType Nonce]
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ n (o : Obs × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (z : (State × List (Fin L → BLSScalar)) × Nonce)
    (hz : z ∈ support (preNonceDraw I k (secret • p256Generator) signedIndex enrollment.issuedLimbs pre
      (Nonce := Nonce))) :
    BbsReplayBound (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth (encodeNonce z.2)
      outside secret outsideShake (wallet z.1.1 z.2 (secret • p256Generator)) (parsed z.2) log qH qG ht hx T U hb V
      (secret • p256Generator) z.1.2 :=
  enrolled_registered_bound_of_bbsReplay (profile := profile) pg (verifier z.2) indexFits GT HT valid k
    schemaWidth (encodeNonce z.2) outside secret outsideShake (wallet z.1.1 z.2 (secret • p256Generator))
    (parsed z.2) log qH qG (shaBudget z.1.1 z.2) (shakeBudget z.1.1 z.2) ht hx T U hb V (secret • p256Generator)
    enrollment z.1.2 signedIndex (preNonceDraw_policy k _ signedIndex enrollment.issuedLimbs pre z hz)
    (domOK z.2) (coreDecoded z.2) (positions z.2) (framed z.2)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
