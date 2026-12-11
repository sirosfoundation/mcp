-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedRecoveryRelations
import DeviceBinding.AnonymousPhysicalTrialEquations

namespace DeviceBinding.AuxiliaryChecks
open DeviceBinding Socket
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]
variable {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
local notation "Words" => ChallengeWords profile limbs cfg.reps cfg.bc
local notation "Reply" => DeviceResponses limbs cfg.reps

/-- The native opening-relation scan uses the hash only at the retained
statement message. -/
theorem nativeOpeningRelations_congr_message [DecidableEq G1] [DecidableEq Tom]
    (pg : PedGens G1) (f g : ByteArray → P256Scalar) (GT HT : Tom)
    (s : DeviceSlotStatement G1 limbs) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (c replay aux : Words) (a b cert : Reply) (forks : TransferForks c aux)
    (i : SMRound) (Q : P256Point) (core : DeviceOpenings)
    (same : f s.val.message = g s.val.message) :
    nativeOpeningRelations (cfg := cfg) pg f GT HT s first c replay aux a b cert forks i Q core =
      nativeOpeningRelations (cfg := cfg) pg g GT HT s first c replay aux a b cert forks i Q core := by
  obtain ⟨stmt,h⟩ := s
  subst limbs
  simp [nativeOpeningRelations, parsedTomOpeningLists, same]

end DeviceBinding.AuxiliaryChecks

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- The selected observed round reads the outside hash at the original
inner message only. -/
theorem observedOpeningRelations_congr_inner
    (f g : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a b link point : Obs) (transfer : Fin limbs → Obs) (i : SMRound)
    (Q : P256Point) (core : DeviceOpenings)
    (diff : ∀ j, ∃ t, ((observationAnswer profile valid a).2.transfer j t) ≠
      ((observationAnswer profile valid (transfer j)).2.transfer j t))
    (same : f (innerMessage pg v a.output) = g (innerMessage pg v a.output)) :
    observedOpeningRelations (profile := profile) pg v f GT HT valid a b link point transfer i Q core diff =
      observedOpeningRelations (profile := profile) pg v g GT HT valid a b link point transfer i Q core diff := by
  unfold observedOpeningRelations
  apply AuxiliaryChecks.nativeOpeningRelations_congr_message
  exact congrArg InnerDigestSigning.p256Representative same


/-- The selected finite scan needs the outside hash at only its original
inner message, even though it examines every physical SM round. -/
theorem selectedOpeningRelations_congr_inner
    (f g : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (s : SelectedViews Obs limbs (PARoles profile)) (Q : P256Point) (core : DeviceOpenings)
    (same : f (innerMessage pg v s.original.output) =
      g (innerMessage pg v s.original.output)) :
    selectedOpeningRelations (profile := profile) pg v f GT HT valid s Q core =
      selectedOpeningRelations (profile := profile) pg v g GT HT valid s Q core := by
  by_cases diff : ∀ j, ∃ t, ((observationAnswer profile valid s.original).2).transfer j t ≠
      ((observationAnswer profile valid (s.transfer j)).2).transfer j t
  · have rounds : (fun i : SMRound => observedOpeningRelations (profile := profile)
        pg v f GT HT valid s.original s.physical (s.field none) (s.field (paChoice profile i))
        s.transfer i Q core diff) =
      (fun i : SMRound => observedOpeningRelations (profile := profile)
        pg v g GT HT valid s.original s.physical (s.field none) (s.field (paChoice profile i))
        s.transfer i Q core diff) := by
      funext i
      exact observedOpeningRelations_congr_inner pg v f g GT HT valid s.original
        s.physical (s.field none) (s.field (paChoice profile i)) s.transfer i Q core diff same
    simp only [selectedOpeningRelations, dite_eq_left diff, rounds]
  · simp only [selectedOpeningRelations, dite_eq_right diff]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

namespace DeviceBinding.AnonymousEnrollment
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaXmd SharedShaReplay CanonicalFourSlot Socket
open Search (PartnerCoins fillSHA)
variable {n reps T U V : Nat}

/-- The selected original partner table leaves a canonically framed device
message at its recorded exterior SHA value. BBS and auxiliary world overrides
occupy disjoint address families. -/
theorem originalPartnerTable_deviceMessage (fits : n*reps ≤ 65536)
    (c : Cache) (outside : ByteArray → BindingDigest) (x : PartnerCoins n reps T U V)
    (t nonce holder : ByteArray) (ns : 16 ≤ nonce.size) (hs : 32 ≤ holder.size) :
    originalPartnerTable c outside x (deviceMessageAddress t nonce holder) =
      fillSHA c outside (deviceMessageAddress t nonce holder) := by
  let addr := deviceMessageAddress t nonce holder
  have raw := world_device_message fits (bbsOutside (fillSHA c outside) x.1) x.2.1
    t nonce holder ns hs
  have clear : readFirst bbsTag addr = none := by
    cases e : readFirst bbsTag addr with
    | none => rfl
    | some d => exact (deviceMessage_ne_xmdBlock t nonce holder ns hs d.val 1 bbsTag
        bbsTag_public ((readFirst_spec bbsTag addr d).mp e)).elim
  change sha _ _ addr = _
  rw [raw]
  change readFirst bbsTag (deviceMessageAddress t nonce holder) = none at clear
  simp only [bbsOutside,joinFirst,clear]


variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {cfg : TransferConfig} [AddCommGroup G1] [Module BLSScalar G1]
variable [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq G1] [DecidableEq Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- On a framed selected original, all opening-relation candidates are
unchanged when the BBS/auxiliary partner table replaces the recorded exterior.
No global equality of the two SHA tables is assumed. -/
theorem selectedOpeningRelations_originalPartnerTable
    {T U V : Nat} (fits : limbs*cfg.reps ≤ 65536) (c : Cache)
    (outside : ByteArray → BindingDigest) (x : PartnerCoins limbs cfg.reps T U V)
    (GT HT : Tom) (valid : cfg.Valid)
    (s : SelectedViews (InnerDigestNative.Observation Out limbs cfg.reps)
      limbs (PARoles profile)) (Q : P256Point) (core : DeviceOpenings)
    (framed : ∃ t nonce holder, innerMessage pg v s.original.output =
      deviceMessageAddress t nonce holder ∧ 16 ≤ nonce.size ∧ 32 ≤ holder.size) :
    selectedOpeningRelations (profile := profile) pg v (originalPartnerTable c outside x)
      GT HT valid s Q core =
    selectedOpeningRelations (profile := profile) pg v (fillSHA c outside)
      GT HT valid s Q core := by
  obtain ⟨t,nonce,holder,frame,ns,hs⟩ := framed
  apply selectedOpeningRelations_congr_inner pg v
  rw [frame]
  exact originalPartnerTable_deviceMessage fits c outside x t nonce holder ns hs

end DeviceBinding.AnonymousEnrollment
