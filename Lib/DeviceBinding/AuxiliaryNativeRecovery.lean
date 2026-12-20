-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryScheduledChecks
import DeviceBinding.ShakeForkAuxiliaryChecks

namespace DeviceBinding.AuxiliaryChecks
open Socket

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
local notation "Words" => ChallengeWords profile limbs cfg.reps cfg.bc
local notation "Reply" => DeviceResponses limbs cfg.reps

/-- Keep the output of the physical signature search and the concrete lists
of potential Tom or BLS opening conflicts. The only transport is along the
length recorded by the native statement reader. -/
def nativeRecoveryOutcome (pg : PedGens G1) (hash : ByteArray → P256Scalar) (GT HT : Tom)
    (s : DeviceSlotStatement G1 limbs) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (c replay aux : Words) (a b cert : Reply) (forks : TransferForks c aux)
    (i : SMRound) (Q : P256Point) (core : DeviceOpenings) : Prop := by
  obtain ⟨stmt,h⟩ := s
  subst limbs
  exact ParsedRecoveryOutcome (stmt := stmt) (cfg := cfg) hash GT HT first c replay aux a b cert forks i Q ∨
    ∃ x y, (x,y) ∈ ((transferFamily forks a cert).map TransferOpenings.blsPair).zip core ∧ PedRel pg x y

/-- Consume real native verifier checks at a shared registered statement and
announcement. Each selected response carries its own digest and projected
challenge words. The public signature search uses only the physical pair. -/
theorem native_search_at_enrollment (pg : PedGens G1) (hash : ByteArray → P256Scalar) (GT HT : Tom)
    (s : DeviceSlotStatement G1 limbs) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (c replay link sm : BindingDigest × Words) (tr : Fin limbs → BindingDigest × Words)
    (a b l m : Reply) (t : Fin limbs → Reply)
    (orig : nativeDeviceChecks p256_order_annihilates hash pg GT HT s (⟨first,a⟩,c))
    (physical : nativeDeviceChecks p256_order_annihilates hash pg GT HT s (⟨first,b⟩,replay))
    (transfers : ∀ j, nativeDeviceChecks p256_order_annihilates hash pg GT HT s (⟨first,t j⟩,tr j))
    (linked : nativeDeviceChecks p256_order_annihilates hash pg GT HT s (⟨first,l⟩,link))
    (rounds : nativeDeviceChecks p256_order_annihilates hash pg GT HT s (⟨first,m⟩,sm))
    (diff : ∀ j, ∃ h, c.2.transfer j h ≠ (tr j).2.transfer j h)
    (linkDiff : fieldChallenge c.2.link ≠ fieldChallenge link.2.link)
    (i : SMRound) (changed : c.2.smBit i ≠ replay.2.smBit i)
    (pa : paChallenge c.2 i ≠ paChallenge replay.2 i ∨ paChallenge c.2 i ≠ paChallenge sm.2 i)
    (Q : P256Point) (enrollment : DeviceEnrollment s.val.limbBits Q) (core : DeviceOpenings)
    (opens : List.Forall₂ (Opens pg) s.val.commitments core)
    (values : core.map (fun op => op.1.val) = enrollment.issuedLimbs) :
    nativeRecoveryOutcome pg hash GT HT s first c.2 replay.2 (words c.2 (fun j => (tr j).2) link.2 sm.2)
      a b (responses a t l m) diff i Q core := by
  obtain ⟨stmt,h⟩ := s
  subst limbs
  exact search_at_enrollment pg orig physical transfers linked rounds diff linkDiff i changed pa Q enrollment core opens values

end DeviceBinding.AuxiliaryChecks
