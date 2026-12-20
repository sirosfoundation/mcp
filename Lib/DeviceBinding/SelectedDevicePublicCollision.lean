-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedDeviceCollisionTrials
import DeviceBinding.BbsSelectedPublicCollision

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

noncomputable abbrev deviceTrialLoss (limbs T U count q : Nat) : ℝ≥0∞ :=
  ((2 + limbs*(T+1)*2 + (count+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
    ((((2*q+5) * ((2*q+5)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))

def deviceSelectedBad {R : Type} {bits T U : Nat} (fits : bits ≤ 256)
    (parsed : ParsedBindingTail pg v) (rounds : R → SMRound) (score : Obs × SigningLog → Bool)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs cfg.reps)
    (G : Joint) (x : Sample) (xs : SearchCoins cfg.reps T U) : Prop :=
  let base := bbsOutside outside s
  let record : SearchRecord Obs limbs cfg.reps T U := (x,((fun u => G (u,s),w),xs))
  selectedCollision pg v rounds (sha base w) parsed (selectedViews fits base rounds score (·.binding) record)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Fixed device search coins may select an arbitrary accepting partner. On a
single public table the union bound charges actual trial readers, including the fallback. -/
theorem deviceSelectedCollision_signed {R : Type} [Fintype R] {bits T U : Nat} (fits : bits ≤ 256)
    (indexFits : limbs*cfg.reps ≤ 65536) (parsed : ParsedBindingTail pg v)
    (rounds : R → SMRound) (x : Sample) (xs : SearchCoins cfg.reps T U)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client ((Obs × SigningLog) × (Obs × SigningLog)))
    (log : SigningLog) (q : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ score : Obs × SigningLog → Bool,
      Pr{let zg ← (do let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
                      let G ← jointOutputs (bbsOutsideBytes z.2) secret shake P log
                      pure (z,(G : Joint)))}[
        deviceSelectedBad pg v fits parsed rounds score (bbsOutsideBytes zg.1.2) zg.1.1.2 zg.1.1.1 zg.2 x xs] ≤
          deviceTrialLoss limbs T U (Fintype.card R) q := by
  classical
  obtain ⟨draw, bound, law⟩ := jointOutputs_independent_client (limbs := limbs) (reps := cfg.reps)
    secret shake P log budget
  let I := DeviceTrialIndex limbs T U R
  let tests := fun c (i : I) => let (role,site) := indexedDeviceTrial rounds xs i
                                checkedAddresses (trialAddresses pg v parsed c role site)
  let clients := (finite_private_support draw).toFinset
  let per := fun c (i : I) => possibleQueryKeys (tests c i)
  let footprint := clients.biUnion fun c => Finset.univ.biUnion (per c)
  refine ⟨footprint, fun keys subset score => ?_⟩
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
  let test := fun (i : I) (z : BbsWorldDraw limbs cfg.reps keys) =>
    let rs := indexedDeviceTrial rounds xs i
    let a := run (trialAddresses pg v parsed c rs.1 rs.2) (bbsPublicFunction z)
    collideAt (bbsPublicFunction z) a.1 a.2
  have one (i : I) : Pr{let z ← world}[test i z] ≤
      (((2*q+5)*((2*q+5)-1)/2 : Nat) : ℝ≥0∞) * (2*(2^256 : ℝ≥0∞)⁻¹) := by
    apply deviceTrial_sites_collision_le pg v indexFits parsed c _ _ q (bound c hc) keys
    apply (allQueriesSatisfy_possibleQueryKeys (tests c i)).mono
    intro k hk
    apply subset
    change k ∈ clients.biUnion _
    rw [Finset.mem_biUnion]
    refine ⟨c,(Set.Finite.mem_toFinset _).mpr hc, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨i,Finset.mem_univ _,hk⟩
  have union := prEvent_exists_le_card_mul world test one
  rw [show Fintype.card I = _ from deviceTrialIndex_card limbs T U R] at union
  simp only [prEvent_norm]
  refine (prEvent_mono world _ _ (fun z hit => ?_)).trans union
  let base := bbsOutside (bbsOutsideBytes z.2) z.1.2
  let F := fun w : World limbs cfg.reps => family z c (w,z.1.2)
  let record : SearchRecord Obs limbs cfg.reps T U := (x,((F,z.1.1),xs))
  obtain ⟨i, hi⟩ := selectedCollision_in_trials pg v fits base parsed rounds score record hit
  refine ⟨i,?_⟩
  dsimp only [test]
  change collideAt (sha base z.1.1)
    (run (trialAddresses pg v parsed c _ _) (sha base z.1.1)).1
    (run (trialAddresses pg v parsed c _ _) (sha base z.1.1)).2
  rw [trialAddresses_registered pg v indexFits parsed c base F (fun _ => rfl)]
  exact hi

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
