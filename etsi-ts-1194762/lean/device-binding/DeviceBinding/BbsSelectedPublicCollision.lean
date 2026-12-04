-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsPublicExecution
import DeviceBinding.PublicShaPrivateTape

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem finite_private_support {A : Type} (draw : ProbComp A) : (support draw).Finite := by
  induction draw using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    apply (Set.finite_iUnion ih).subset
    intro x hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨v, _, h⟩ := hx
    exact Set.mem_iUnion.mpr ⟨v,h⟩

private theorem common_trial_keys {A : Type} (draw : ProbComp (OracleComp RawSHA A)) (payload : A → ByteArray) :
    ∃ footprint : Finset ByteArray, ∀ P ∈ support draw, ∀ word : BindingDigest,
      AllQueriesSatisfy (checkTrial P payload word) (· ∈ footprint) := by
  classical
  let clients := (finite_private_support draw).toFinset
  let per := fun P word => possibleQueryKeys (checkTrial P payload word)
  refine ⟨clients.biUnion (fun P => Finset.univ.biUnion (per P)), ?_⟩
  intro P hp word
  apply (allQueriesSatisfy_possibleQueryKeys _).mono
  intro k hk
  apply Finset.mem_biUnion.mpr
  refine ⟨P,(Set.Finite.mem_toFinset _).mpr hp, ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨word,Finset.mem_univ word,hk⟩

def bbsOutsideBytes {keys : Finset ByteArray} (f : ↥keys → BindingDigest) (k : ByteArray) : BindingDigest :=
  if h : k ∈ keys then f ⟨k,h⟩ else 0

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem selected_for_client (fits : limbs*cfg.reps ≤ 65536) (score : Obs × SigningLog → Bool)
    (P : OracleComp RawSHA (PhysicalReport Obs Obs)) (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q)
    (keys : Finset ByteArray) {V : Nat} (ys : Fin V → BindingDigest)
    (covers : ∀ i, AllQueriesSatisfy (checkTrial P (fun r => bbsPayload pg v r.1.1.1.output) (ys i)) (· ∈ keys)) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
      BbsB0Collision pg v (bbsOutsideBytes z.2) score
        (fun ws => run P (sha (bbsOutside (bbsOutsideBytes z.2) ws.2) ws.1)) z.1.1 z.1.2 ys] ≤
      V * ((((2*q+3) * ((2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let payload := fun r : PhysicalReport Obs Obs => bbsPayload pg v r.1.1.1.output
  let atTrial := fun i (z : BbsWorldDraw limbs cfg.reps keys) =>
    let result := run (checkTrial P payload (ys i)) (bbsPublicFunction z)
    result.1.1 ≠ result.1.2 ∧ result.2.1 = result.2.2
  refine (prEvent_mono _ _ (fun z => ∃ i, atTrial i z) (fun z h => ?_)).trans ?_
  · obtain ⟨i,hit⟩ := selectedBbsCollision_in_trials pg v fits (bbsOutsideBytes z.2) score _ P
      (fun _ _ => rfl) z.1.1 z.1.2 ys h
    refine ⟨i,?_⟩
    dsimp only [atTrial]
    have eq (table) : run (checkTrial P payload (ys i)) table =
        let p := run (bbsTrialPayloads P payload (ys i)) table
        (p,table (b0Key p.1 bbsTag),table (b0Key p.2 bbsTag)) := by
      simp only [run,checkTrial,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]
      rfl
    rw [eq]
    exact hit
  · simpa only [Fintype.card_fin] using prEvent_exists_le_card_mul _ atTrial
      (fun i => sampledBbsTrial_collision_le fits P payload (ys i) q budget keys (covers i))

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The selected BBS seed collision of the registered signed search is bounded over a single
public SHA table. One common finite footprint works for every fixed list of trial words and
every score. Its size does not enter the loss. -/
theorem registeredBbsCollision_public_bound (fits : limbs*cfg.reps ≤ 65536)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client ((Obs × SigningLog) × (Obs × SigningLog)))
    (log : SigningLog) (q : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    ∀ (score : Obs × SigningLog → Bool) {V : Nat} (ys : Fin V → BindingDigest),
      Pr{let zg ← (do
        let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
        let G ← jointOutputs (bbsOutsideBytes z.2) secret shake P log
        pure (z,(G : Joint)))}[
        BbsB0Collision pg v (bbsOutsideBytes zg.1.2) score zg.2 zg.1.1.1 zg.1.1.2 ys] ≤
        V * ((((2*q+3) * ((2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  obtain ⟨draw, bound, law⟩ := jointOutputs_independent_client (limbs := limbs) (reps := cfg.reps)
    secret shake P log budget
  obtain ⟨footprint, cover⟩ := common_trial_keys draw (fun r => bbsPayload pg v r.1.1.1.output)
  refine ⟨footprint, fun keys sub score V ys => ?_⟩
  let world := ($ᵗ (BbsWorldDraw limbs cfg.reps keys) : ProbComp _)
  let family := fun (z : BbsWorldDraw limbs cfg.reps keys) (c : OracleComp RawSHA (PhysicalReport Obs Obs))
    (ws : World limbs cfg.reps × SeedTable) => run c (sha (bbsOutside (bbsOutsideBytes z.2) ws.2) ws.1)
  have reorder : (do let z ← world
                     let G ← jointOutputs (bbsOutsideBytes z.2) secret shake P log
                     pure (z,(G : Joint))) =ᵈ
      (do let c ← draw
          let z ← world
          pure (z,family z c)) := by
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap world draw _)
    apply _root_.EvalDistEq.bind_right
    intro z
    have hz := ((law (bbsOutsideBytes z.2)).symm).map (Prod.mk z)
    simpa only [family,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] using hz
  rw [reorder.prEvent_eq]
  apply prEvent_bind_le_of_forall_le_of_support
  intro c hc
  simpa only [prEvent_norm,world,family] using
    selected_for_client pg v fits score c q (bound c hc) keys ys
      (fun i => (cover c hc (ys i)).mono (fun _ hk => sub hk))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
