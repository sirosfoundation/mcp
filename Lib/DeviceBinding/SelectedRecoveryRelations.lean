-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ObservedRecoveryRelations

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket

section Select
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq F]

/-- Test the actual socket relation on a finite vector using only public group arithmetic. -/
def relationPass (gens : List G) (v : List F) : Bool :=
  v.length == gens.length && v.any (fun x => x != 0) && (List.zipWith (· • ·) v gens).sum == 0

@[simp] theorem relationPass_iff (gens : List G) (v : List F) :
    relationPass gens v = true ↔ IsGenRel gens v := by
  simp [relationPass,IsGenRel,and_assoc]

def firstRelation (gens : List G) (vs : List (List F)) : List F :=
  (vs.find? (relationPass gens)).getD []

theorem firstRelation_valid (gens : List G) (vs : List (List F)) {r : List F} (mem : r ∈ vs)
    (win : IsGenRel gens r) : IsGenRel gens (firstRelation gens vs) := by
  unfold firstRelation
  cases h : vs.find? (relationPass gens) with
  | none => exact (List.find?_eq_none.mp h r mem ((relationPass_iff gens r).mpr win)).elim
  | some p => exact (relationPass_iff gens p).mp (List.find?_some h)
end Select

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Scan each of the 128 physical bit rounds and its selected PA replay. The actual words decide whether
the limb transfer fork exists. All candidate lists are determined by the retained record. -/
noncomputable def selectedOpeningRelations (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (s : SelectedViews Obs limbs (PARoles profile)) (Q : P256Point) (core : DeviceOpenings) :
    List TomScalar × List BLSScalar :=
  let word := fun o : Obs => (observationAnswer profile valid o).2
  if diff : ∀ j, ∃ t, (word s.original).transfer j t ≠ (word (s.transfer j)).transfer j t then
    let rounds := List.ofFn fun i : SMRound => observedOpeningRelations (profile := profile) pg v outside GT HT valid
      s.original s.physical (s.field none) (s.field (paChoice profile i)) s.transfer i Q core diff
    (firstRelation [GT,HT] (rounds.map Prod.fst), firstRelation [pg.Y0,pg.Y1] (rounds.map Prod.snd))
  else ([],[])

/-- Replaces the existential round of selected recovery by one physical candidate or the concrete outputs
of two finite generator-relation algorithms. Applies to shared-bit and separate-PA. -/
theorem selectedRecovery_candidate_or_relations (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (s : SelectedViews Obs limbs (PARoles profile)) (Q : P256Point) (core : DeviceOpenings)
    (digest : outside (innerMessage pg v s.original.output) = s.original.inner)
    (outcome : selectedRecovery (profile := profile) pg v outside GT HT valid s Q core) :
    let coeffs := selectedOpeningRelations (profile := profile) pg v outside GT HT valid s Q core
    (∃ sig, (ShakeFork.registeredSearch (profile := profile) pg v valid Q s.original s.physical).1 = some sig ∧
      SMBitForkCandidateValid p256_order_annihilates Q (signingTarget v.device s.original.output).presentedK
        (InnerDigestSigning.p256Representative s.original.inner) sig) ∨
      IsGenRel [GT,HT] coeffs.1 ∨ IsGenRel [pg.Y0,pg.Y1] coeffs.2 := by
  obtain ⟨i,diff,obs⟩ := outcome
  have one := observedRecovery_candidate_or_relations (profile := profile) pg v outside GT HT valid
    s.original s.physical (s.field none) (s.field (paChoice profile i)) s.transfer i Q core diff digest obs
  intro coeffs
  let round := fun j : SMRound => observedOpeningRelations (profile := profile) pg v outside GT HT valid
    s.original s.physical (s.field none) (s.field (paChoice profile j)) s.transfer j Q core diff
  have mem : round i ∈ List.ofFn round := List.mem_ofFn.mpr ⟨i,rfl⟩
  rcases one with sig | tom | bls
  · exact Or.inl sig
  · right; left
    simpa only [coeffs,selectedOpeningRelations,dite_eq_left diff] using
      firstRelation_valid [GT,HT] ((List.ofFn round).map Prod.fst) (List.mem_map.mpr ⟨_,mem,rfl⟩) tom
  · right; right
    simpa only [coeffs,selectedOpeningRelations,dite_eq_left diff] using
      firstRelation_valid [pg.Y0,pg.Y1] ((List.ofFn round).map Prod.snd) (List.mem_map.mpr ⟨_,mem,rfl⟩) bls

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
