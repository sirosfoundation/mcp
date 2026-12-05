-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationMultiEnrollment

/-! # The device of a matched issued credential

A compatible pair identifies the device of the recovered credential from its
complete signed vector and the issuer's successful log. This conclusion needs
no disclosed account selector and does not compare the credential's device
with a device chosen before the presentation.
-/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Even if two successful records contain the same full signed vector, its
registered device positions determine the same P-256 point in both records. -/
theorem RegisteredPresentationIssuance.publicKey_eq_of_messages_eq
    {Id : Type} {L width limbs : Nat} {registry : PresentationEnrollmentRegistry Id L width limbs}
    (first second : RegisteredPresentationIssuance registry) (same : first.record.messages = second.record.messages) :
    first.record.publicKey = second.record.publicKey := by
  have limbsEq : (registry.enrollment first.owner).issuedLimbs = (registry.enrollment second.owner).issuedLimbs :=
    first.limbs_signed.symm.trans (by rw [same]; exact second.limbs_signed)
  rw [first.publicKey_matches, second.publicKey_matches]
  apply p256CanonicalCoordinates_injective
  rw [(registry.enrollment first.owner).publicPoint, (registry.enrollment second.owner).publicPoint, limbsEq]

namespace CanonicalFourSlot

variable {Id G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Signing.Log P256Scalar ByteArray
local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The selected EV-3 positions read the device values of each record under
its own enrolled point. -/
theorem presentation_registeredIssuance_agrees (o : Out)
    (entry : RegisteredPresentationIssuance registry)
    (positions : PresentationEnrollmentIndexes (codec := codec) scalar pg core registry o) :
    IssuanceAgrees (codec := codec) scalar pg core (registry.enrollment entry.owner) o entry.record := by
  obtain ⟨len, hindex⟩ := positions
  exact issuanceAgrees_of_ev3 scalar pg core (registry.enrollment entry.owner) o entry.record
    registry.deviceIndex len hindex entry.publicKey_matches entry.limbs_signed

/-- An issuance outside the challenged enrollment comes from a different
owner in the actual successful log. Its full vector is the precise BBS core
return, and its own device agrees with the original statement's EV-3 wiring. -/
theorem presentation_otherIssuance_logged_owner (target : Id) (issued : List (RegisteredPresentationIssuance registry))
    (base : LoggedOutput) (π₂ : ReplayProof)
    (positions : PresentationEnrollmentIndexes (codec := codec) scalar pg core registry base.1.1)
    (other : PresentationOtherIssuance device scalar messageHash pg GT HT ok core plugins
      (registry.enrollment target) (issued.map RegisteredPresentationIssuance.record) base π₂) :
    ∃ entry ∈ issued, entry.owner ≠ target ∧
      entry.record.domain = core.domain ((scalar 0).statement base.1.1) ∧
      (∃ ops A e, (X).coreRes base.1 (π₂ 0) = .sig ops entry.record.messages A e) ∧
      IssuanceAgrees (codec := codec) scalar pg core (registry.enrollment entry.owner) base.1.1 entry.record := by
  obtain ⟨ops, m, A, e, hcore, ⟨r, hr, hdom, hm⟩, hnone⟩ := other
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hr
  have agrees := presentation_registeredIssuance_agrees scalar pg core registry base.1.1 entry positions
  have notTarget : entry.owner ≠ target := by
    intro same
    exact hnone ⟨entry.record, List.mem_map.mpr ⟨entry, hentry, rfl⟩, hdom, hm, same ▸ agrees⟩
  exact ⟨entry, hentry, notTarget, hdom, ⟨ops, A, e, hm ▸ hcore⟩, agrees⟩

/-- The actual recovered device signature is valid under the indicated key,
on the original signing bytes and at the original presented nonce point. -/
def PresentationSignatureAt (Q : P256Point) (base : LoggedOutput) (π₂ : ReplayProof) : Prop :=
  let _ := p256ScalarModule p256_order_annihilates
  let target := signingTarget device base.1.1
  ∃ signature, presentationRecover device scalar messageHash pg GT HT ok core plugins (some (base, π₂)) = some signature ∧
    Signing.verificationPoint p256Generator Q (messageHash target.message) signature = target.presentedK ∧
    SignatureValid p256XModOrder p256Generator Q (messageHash target.message) signature.1 signature.2

variable [DecidableEq G1] [DecidableEq Tom]

/-- On a compatible pair whose BBS signature matches an issued vector in
the statement's domain, route device extraction to that record's own point.
The original signing log can be arbitrary because this conclusion is signature
validity at that point. -/
theorem presentation_matchedIssuance_signature_or_break
    (hwired : (X).Wired) (k : I.K) (base : LoggedOutput) (π₂ : ReplayProof)
    (record : PresentationIssuance L) {Q : P256Point} (enrollment : DeviceEnrollment cfg.bx Q)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (matched : record.domain = core.domain ((scalar 0).statement base.1.1) ∧
      ∃ ops A e, (X).coreRes base.1 (π₂ 0) = .sig ops record.messages A e)
    (agrees : IssuanceAgrees (codec := codec) scalar pg core enrollment base.1.1 record) :
    PresentationSignatureAt device scalar messageHash pg GT HT ok core plugins record.publicKey base π₂ ∨
    PresentationBad device scalar messageHash pg GT HT ok core plugins k (some (base, π₂)) := by
  let _ := p256ScalarModule p256_order_annihilates
  rw [agrees.1]
  have hp := (Signing.loggedSetting_compatPairs S (X).slot base π₂).mp hpair
  have joint := jointMeaning X
    (socket_coreSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    (socket_plugSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    hwired k base.1 π₂ hok hpk hp
  obtain ⟨_, logOps, logA, logE, fromLog⟩ := matched
  have enrolled : enrollment.matchesCore ((X).wire 2 base.1) ((X).coreRes base.1 (π₂ 0)) := by
    intro ops m A e extracted
    have same := fromLog.symm.trans extracted
    cases same
    have coreSound := joint.1
    rw [fromLog] at coreSound
    exact (wiredDeviceLimbValues_eq_issued (deviceWire codec) logOps _ record.messages coreSound.2.1).trans agrees.2
  have fresh : Signing.MessageFresh ([] : Signing.Log P256Scalar ByteArray) (signingTarget device base.1.1).message := by
    simp [Signing.MessageFresh]
  rcases selectedLateOriginalWin_or_break device scalar p256_order_annihilates messageHash pg GT HT ok core plugins
    k Q enrollment base.1 π₂ [] [] hp joint enrolled fresh with win | broken
  · obtain ⟨target, signature, htarget, hsignature, _, hpoint, hvalid⟩ := win
    have sameTarget : signingTarget device base.1.1 = target := Option.some.inj htarget
    subst target
    exact Or.inl ⟨signature, hsignature, hpoint, hvalid⟩
  · exact Or.inr ⟨base, π₂, rfl, broken⟩

/-- In the outside-enrollment branch of the unselected verifier, a compatible
pair recovers the presentation's signature at the logged owner's device or a
named break. No public account check is used. -/
theorem presentation_otherIssuance_logged_owner_signature_or_break
    (hwired : (X).Wired) (k : I.K) (target : Id) (issued : List (RegisteredPresentationIssuance registry))
    (base : LoggedOutput) (π₂ : ReplayProof)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (positions : PresentationEnrollmentIndexes (codec := codec) scalar pg core registry base.1.1)
    (other : PresentationOtherIssuance device scalar messageHash pg GT HT ok core plugins
      (registry.enrollment target) (issued.map RegisteredPresentationIssuance.record) base π₂) :
    ∃ entry ∈ issued, entry.owner ≠ target ∧
      entry.record.domain = core.domain ((scalar 0).statement base.1.1) ∧
      (∃ ops A e, (X).coreRes base.1 (π₂ 0) = .sig ops entry.record.messages A e) ∧
      IssuanceAgrees (codec := codec) scalar pg core (registry.enrollment entry.owner) base.1.1 entry.record ∧
      (PresentationSignatureAt device scalar messageHash pg GT HT ok core plugins entry.record.publicKey base π₂ ∨
        PresentationBad device scalar messageHash pg GT HT ok core plugins k (some (base, π₂))) := by
  obtain ⟨entry, mem, different, domain, signature, agrees⟩ :=
    presentation_otherIssuance_logged_owner device scalar messageHash pg GT HT ok core plugins registry
      target issued base π₂ positions other
  exact ⟨entry, mem, different, domain, signature, agrees,
    presentation_matchedIssuance_signature_or_break device scalar messageHash pg GT HT ok core plugins
      hwired k base π₂ entry.record (registry.enrollment entry.owner) hok hpk hpair ⟨domain, signature⟩ agrees⟩

end CanonicalFourSlot
end DeviceBinding
