-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedDevicePublicCollision
import DeviceBinding.BbsSearchPublicCollision

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Device anchor and field-seed collision terms of the actual retained search. The
outside bytes, signed family, SHAKE sample, all partner choices and all replays are averaged. -/
theorem deviceSearch_public_collision_le {R : Type} [Fintype R] {bits : Nat} (fits : bits ≤ 256)
    (indexFits : limbs*cfg.reps ≤ 65536) (rounds : R → SMRound) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (P : OracleComp Client Out) (log : SigningLog) (cost : Nat)
    (spent : PFunctor.FreeM.IsChargeBound (observePublicPass (profile := profile) pg v parsed P) clientShaCharge cost)
    (T U : Nat) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ (score : Obs × SigningLog → Bool) (V : Nat),
        Pr{let z ← (do
          let ext ← $ᵗ (↥keys → BindingDigest)
          let r ← bbsSearch (profile := profile) pg v (bbsOutsideBytes ext) secret outsideShake parsed P log T U V
          pure (ext,r))}[
          let base := bbsOutside (bbsOutsideBytes z.1) z.2.1.1
          selectedCollision pg v rounds (sha base z.2.2.2.1.2) parsed
            (selectedViews fits base rounds score (·.binding) z.2.2)] ≤
          deviceTrialLoss limbs T U (Fintype.card R) (cost+cost) := by
  classical
  let pass := observePublicPass (profile := profile) pg v parsed P
  let pair := fun x : Sample => physicalReportClient pass (registeredChoice outsideShake x pass)
  have both (x : Sample) : PFunctor.FreeM.IsChargeBound (pair x) clientShaCharge (cost+cost) :=
    physicalReportClient_shaBudget pass _ cost cost spent (fun _ => spent)
  let Y := SearchCoins cfg.reps T U
  choose need good using fun x : Sample × Y => deviceSelectedCollision_signed pg v fits indexFits parsed rounds
    x.1 x.2 secret (joinedShake outsideShake x.1.1) (pair x.1) log (cost+cost) (both x.1)
  refine ⟨Finset.univ.biUnion need, fun keys subset score V => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let joint := fun (x : Sample) (ext : E) => jointOutputs (limbs := limbs) (reps := cfg.reps)
    (bbsOutsideBytes ext) secret (joinedShake outsideShake x.1) (pair x) log
  let bad := fun (ext : E) (s : SeedTable) (w : W) (x : Sample) (xs : Y) (G : Joint) =>
    decide (deviceSelectedBad pg v fits parsed rounds score (bbsOutsideBytes ext) s w G x xs)
  let tail := fun (a : E × SeedTable × Sample × W × Y) =>
    (fun G => bad a.1 a.2.1 a.2.2.2.1 a.2.2.1 a.2.2.2.2 G) <$> joint a.2.2.1 a.1
  let event := fun (z : E × (SeedTable × (Fin V → BindingDigest) × Joint) × SearchRecord Obs limbs cfg.reps T U) =>
    let base := bbsOutside (bbsOutsideBytes z.1) z.2.1.1
    decide (selectedCollision pg v rounds (sha base z.2.2.2.1.2) parsed
      (selectedViews fits base rounds score (·.binding) z.2.2))
  let search := (do let ext ← $ᵗ E
                    let r ← bbsSearch (profile := profile) pg v (bbsOutsideBytes ext) secret outsideShake parsed P log T U V
                    pure (ext,r))
  have one : event <$> search =ᵈ ($ᵗ (E × SeedTable × Sample × W × Y) >>= tail) := by
    simp only [search,event,bbsSearch,tail,
      SampleableType.uniformSample_prod_eq_bind E (SeedTable × Sample × W × Y),
      SampleableType.uniformSample_prod_eq_bind SeedTable (Sample × W × Y),
      SampleableType.uniformSample_prod_eq_bind Sample (W × Y),
      SampleableType.uniformSample_prod_eq_bind W Y, bind_assoc, pure_bind, map_bind, map_pure]
    apply _root_.EvalDistEq.bind_right
    intro ext
    apply _root_.EvalDistEq.bind_right
    intro s
    apply _root_.EvalDistEq.bind_right
    intro x
    refine EvalDistEq.trans (_root_.EvalDistEq.bind_right (joint x ext) fun G =>
      _root_.EvalDistEq.bind_right ($ᵗ W) fun w => _root_.EvalDistEq.bind_right ($ᵗ Y) fun xs =>
        OracleComp.EvalDistEq.bind_const ($ᵗ (Fin V → BindingDigest)) (pure (bad ext s w x xs G))) ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro w
    simpa only [map_eq_bind_pure_comp,Function.comp_def] using
      OracleComp.EvalDistEq.bind_bind_swap (joint x ext) ($ᵗ Y) (fun G xs => pure (bad ext s w x xs G))
  let e := outsideSearchDrawEquiv E W SeedTable Sample Y
  have two := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.symm.bijective).bind_left tail
  have target := one.trans two.symm
  have hp := target.prEvent_eq (· = true)
  simp only [prEvent_map] at hp
  simp only [event,decide_eq_true_eq] at hp
  rw [hp]
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind,bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro x
  simp only [bind_pure_comp,bind_map_left]
  rw [SampleableType.uniformSample_prod_eq_bind Y (BbsWorldDraw limbs cfg.reps keys),bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro xs
  have bound := good (x,xs) keys (searchFootprint_subset need (x,xs) keys subset) score
  simp only [bind_pure_comp,bind_map_left]
  change Pr{let b ← ($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>=
    fun z => bad z.2 z.1.2 z.1.1 x xs <$> joint x z.2}[b = true] ≤ _
  let jointRun := (do let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
                      let G ← joint x z.2
                      pure (z,G))
  let detect := fun zg : BbsWorldDraw limbs cfg.reps keys × Joint =>
    bad zg.1.2 zg.1.1.2 zg.1.1.1 x xs zg.2
  have push : detect <$> jointRun = (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>=
      fun z => bad z.2 z.1.2 z.1.1 x xs <$> joint x z.2) := by
    simp only [jointRun,detect,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rw [← push,prEvent_map]
  simpa only [detect,bad,decide_eq_true_eq] using bound

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Both SHA collision disjuncts of the enrolled authentication bound, in the same original
registered experiment with one outside draw. No disjointness or independence between them is needed. -/
theorem enrolledSearch_public_collisions_le {R : Type} [Fintype R] {bits : Nat} (fits : bits ≤ 256)
    (indexFits : limbs*cfg.reps ≤ 65536) (rounds : R → SMRound) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (P : OracleComp Client Out) (log : SigningLog) (cost : Nat)
    (spent : PFunctor.FreeM.IsChargeBound (observePublicPass (profile := profile) pg v parsed P) clientShaCharge cost)
    (T U : Nat) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ (score : Obs × SigningLog → Bool) (V : Nat),
        Pr{let z ← (do
          let ext ← $ᵗ (↥keys → BindingDigest)
          let r ← bbsSearch (profile := profile) pg v (bbsOutsideBytes ext) secret outsideShake parsed P log T U V
          pure (ext,r))}[
          let base := bbsOutside (bbsOutsideBytes z.1) z.2.1.1
          selectedCollision pg v rounds (sha base z.2.2.2.1.2) parsed
            (selectedViews fits base rounds score (·.binding) z.2.2) ∨
          BbsB0Collision pg v (bbsOutsideBytes z.1) score z.2.1.2.2 z.2.2.2.1.2 z.2.1.1 z.2.1.2.1] ≤
          deviceTrialLoss limbs T U (Fintype.card R) (cost+cost) +
          V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  obtain ⟨dev,hd⟩ := deviceSearch_public_collision_le (profile := profile) pg v fits indexFits rounds secret
    outsideShake parsed P log cost spent T U
  obtain ⟨bbs,hb⟩ := bbsSearch_public_collision_le (profile := profile) pg v indexFits secret
    outsideShake parsed P log cost spent
  refine ⟨dev ∪ bbs, fun keys incl score V => ?_⟩
  exact (prEvent_or_le _ _ _).trans (add_le_add
    (hd keys (Finset.subset_union_left.trans incl) score V)
    (hb keys (Finset.subset_union_right.trans incl) score T U V))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
