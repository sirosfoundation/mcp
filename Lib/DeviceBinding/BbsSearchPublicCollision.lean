-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsSelectedPublicCollision
import DeviceBinding.AuxiliaryBbsSearch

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

theorem searchFootprint_subset {A B : Type} [Fintype A] [DecidableEq B] (f : A → Finset B)
    (a : A) (s : Finset B) (h : Finset.univ.biUnion f ⊆ s) : f a ⊆ s := by
  intro b hb
  exact h (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,hb⟩)

def outsideSearchDrawEquiv (O W S X Y : Type) : (O × S × X × W × Y) ≃ (X × Y × (W × S) × O) where
  toFun := fun ⟨o,s,x,w,y⟩ => (x,y,(w,s),o)
  invFun := fun ⟨x,y,⟨w,s⟩,o⟩ => (o,s,x,w,y)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The BBS collision term in the retained registered search, averaged over outside SHA
cells, both physical passes, SHAKE choices, the world, and all three sets of trial coins.
The explicit `cost` counts public SHA calls of the wallet together with the actual observer. -/
theorem bbsSearch_public_collision_le (fits : limbs*cfg.reps ≤ 65536)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (P : OracleComp Client Out) (log : SigningLog) (cost : Nat)
    (spent : PFunctor.FreeM.IsChargeBound (observePublicPass (profile := profile) pg v parsed P) clientShaCharge cost) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ (score : Obs × SigningLog → Bool) (T U V : Nat),
        Pr{let z ← (do
          let ext ← $ᵗ (↥keys → BindingDigest)
          let r ← bbsSearch (profile := profile) pg v (bbsOutsideBytes ext) secret outsideShake parsed P log T U V
          pure (ext,r))}[
          BbsB0Collision pg v (bbsOutsideBytes z.1) score z.2.1.2.2 z.2.2.2.1.2 z.2.1.1 z.2.1.2.1] ≤
          V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let pass := observePublicPass (profile := profile) pg v parsed P
  let pair := fun x : Sample => physicalReportClient pass (registeredChoice outsideShake x pass)
  have both (x : Sample) : PFunctor.FreeM.IsChargeBound (pair x) clientShaCharge (cost+cost) :=
    physicalReportClient_shaBudget pass _ cost cost spent (fun _ => spent)
  choose need good using fun x : Sample => registeredBbsCollision_public_bound pg v fits secret
    (joinedShake outsideShake x.1) (pair x) log (cost+cost) (both x)
  refine ⟨Finset.univ.biUnion need, fun keys subset score T U V => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let Y := Fin V → BindingDigest
  let joint := fun (x : Sample) (ext : E) => jointOutputs (limbs := limbs) (reps := cfg.reps)
    (bbsOutsideBytes ext) secret (joinedShake outsideShake x.1) (pair x) log
  let bad := fun (ext : E) (s : SeedTable) (w : W) (ys : Y) (G : Joint) =>
    decide (BbsB0Collision pg v (bbsOutsideBytes ext) score G w s ys)
  let tail := fun (a : E × SeedTable × Sample × W × Y) =>
    (fun G => bad a.1 a.2.1 a.2.2.2.1 a.2.2.2.2 G) <$> joint a.2.2.1 a.1
  let event := fun (z : E × (SeedTable × Y × Joint) × SearchRecord Obs limbs cfg.reps T U) =>
    bad z.1 z.2.1.1 z.2.2.2.1.2 z.2.1.2.1 z.2.1.2.2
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
      _root_.EvalDistEq.bind_right ($ᵗ W) fun w => OracleComp.EvalDistEq.bind_const
        ($ᵗ SearchCoins cfg.reps T U) (do let ys ← $ᵗ Y; pure (bad ext s w ys G))) ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro w
    simpa only [map_eq_bind_pure_comp,Function.comp_def] using
      OracleComp.EvalDistEq.bind_bind_swap (joint x ext) ($ᵗ Y) (fun G ys => pure (bad ext s w ys G))
  let e := outsideSearchDrawEquiv E W SeedTable Sample Y
  have two := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.symm.bijective).bind_left tail
  have target := one.trans two.symm
  have hp := target.prEvent_eq (· = true)
  simp only [prEvent_map] at hp
  change Pr{let z ← search}[BbsB0Collision pg v (bbsOutsideBytes z.1) score z.2.1.2.2 z.2.2.2.1.2 z.2.1.1 z.2.1.2.1] ≤ _
  simp only [event,bad,decide_eq_true_eq] at hp
  rw [hp]
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind,bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro x
  simp only [bind_pure_comp,bind_map_left]
  rw [SampleableType.uniformSample_prod_eq_bind Y (BbsWorldDraw limbs cfg.reps keys),bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro ys
  have incl := searchFootprint_subset need x keys subset
  have bound := good x keys incl score ys
  have arithmetic : 2*(cost+cost)+3 = 4*cost+3 := by omega
  rw [arithmetic] at bound
  simp only [bind_pure_comp,bind_map_left]
  change Pr{let b ← ($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>=
    fun z => bad z.2 z.1.2 z.1.1 ys <$> joint x z.2}[b = true] ≤ _
  let jointRun := (do let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
                      let G ← joint x z.2
                      pure (z,G))
  let detect := fun zg : BbsWorldDraw limbs cfg.reps keys × Joint =>
    bad zg.1.2 zg.1.1.2 zg.1.1.1 ys zg.2
  have push : detect <$> jointRun = (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>=
      fun z => bad z.2 z.1.2 z.1.1 ys <$> joint x z.2) := by
    simp only [jointRun,detect,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rw [← push,prEvent_map]
  simpa only [detect,bad,decide_eq_true_eq] using bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
