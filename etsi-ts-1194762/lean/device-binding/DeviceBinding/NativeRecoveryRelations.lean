-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryNativeRecovery
import DeviceBinding.ParsedRecoveryRelations

namespace DeviceBinding.AuxiliaryChecks
open Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
local notation "Words" => ChallengeWords profile limbs cfg.reps cfg.bc
local notation "Reply" => DeviceResponses limbs cfg.reps

/-- Two lists of coefficients, obtained from the supplied responses and openings by finite scans. -/
def nativeOpeningRelations [DecidableEq G1] [DecidableEq Tom] (pg : PedGens G1) (hash : ByteArray → P256Scalar)
    (GT HT : Tom) (s : DeviceSlotStatement G1 limbs) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (c replay aux : Words) (a b cert : Reply) (forks : TransferForks c aux)
    (i : SMRound) (Q : P256Point) (core : DeviceOpenings) : List TomScalar × List BLSScalar := by
  obtain ⟨stmt,h⟩ := s
  subst limbs
  let ops := parsedTomOpeningLists (stmt := stmt) (cfg := cfg) hash first c replay aux a b cert forks i Q
  exact (openingRelation ⟨GT,HT⟩ (ops.1 ++ ops.2.map fun col => (col.first,col.second)),
    openingRelation pg (((transferFamily forks a cert).map TransferOpenings.blsPair).zip core))

/-- The selected native transcript returns the physical signature or a nonzero relation in one
of the two actual groups. Both relation vectors are outputs of the explicit finite scans. -/
theorem nativeRecovery_signature_or_relations [DecidableEq G1] [DecidableEq Tom]
    (pg : PedGens G1) (hash : ByteArray → P256Scalar) (GT HT : Tom)
    (s : DeviceSlotStatement G1 limbs) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (c replay aux : Words) (a b cert : Reply) (forks : TransferForks c aux)
    (i : SMRound) (Q : P256Point) (core : DeviceOpenings)
    (outcome : nativeRecoveryOutcome pg hash GT HT s first c replay aux a b cert forks i Q core) :
    let h := hash s.val.message
    let physical := smBitForkSearch p256_order_annihilates Q first.noncePoint h c.smBit replay.smBit
      (fun j => (a.sm j).alpha) (fun j => (b.sm j).alpha)
    let coeffs := nativeOpeningRelations (cfg := cfg) pg hash GT HT s first c replay aux a b cert forks i Q core
    (∃ sig, physical.1 = some sig ∧ SMBitForkCandidateValid p256_order_annihilates Q first.noncePoint h sig) ∨
      IsGenRel [GT,HT] coeffs.1 ∨ IsGenRel [pg.Y0,pg.Y1] coeffs.2 := by
  obtain ⟨stmt,h⟩ := s
  subst limbs
  rcases outcome with parsed | ⟨x,y,mem,good⟩
  · rcases parsedRecovery_signature_or_relation (stmt := stmt) (cfg := cfg)
      hash GT HT first c replay aux a b cert forks i Q parsed with sig | tom
    · exact Or.inl sig
    · exact Or.inr (Or.inl tom)
  · exact Or.inr (Or.inr (openingRelation_valid pg _ ⟨(x,y),mem,good⟩))

end DeviceBinding.AuxiliaryChecks
