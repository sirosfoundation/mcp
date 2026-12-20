-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerReplay
import DeviceBinding.CanonicalLiveAuthentication

/-! # Issuance during forks for a single enrolled key

The authentication argument can classify the extracted core signature by
its eligible key limbs and domain. An eligible signature identifies the
enrollment even if it was issued only during a fork. A valid signature
outside that policy remains fresh against every real successful issuance.
The finite list below is used only to instantiate the existing mathematical
case split. The off-policy test itself reads a domain and the designated
attribute positions; it never enumerates the list.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Star Socket

set_option exponentiation.threshold 1024

noncomputable def eligibleVectors {L limbs : Nat} (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat) :
    List (Fin L → BLSScalar) :=
  (Finset.univ.filter fun m => matchesIssuedDeviceValues signedIndex issuedLimbs m = true).toList

@[simp] theorem mem_eligibleVectors {L limbs : Nat} (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (m : Fin L → BLSScalar) :
    m ∈ eligibleVectors signedIndex issuedLimbs ↔ matchesIssuedDeviceValues signedIndex issuedLimbs m = true := by
  simp [eligibleVectors]

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Output" => Out × (Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

def OffPolicy (k : I.K) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (domain : BLSScalar) (m : Fin L → BLSScalar) : Prop :=
  domain ≠ I.dom (I.pk k) ∨ matchesIssuedDeviceValues signedIndex issuedLimbs m = false

omit [AddCommGroup G1] [Module BLSScalar G1] in
theorem eligibleLog_absence (k : I.K) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (values : List Nat) (domain : BLSScalar) (m : Fin L → BLSScalar) :
    (¬ ∃ r ∈ enrolledIssuerLog I k Q (eligibleVectors signedIndex values),
      r.domain = domain ∧ r.messages = m) ↔ OffPolicy (I := I) k signedIndex values domain m := by
  by_cases hd : domain = I.dom (I.pk k)
  · subst domain
    rw [enrolledIssuerLog_unissued_iff, mem_eligibleVectors]
    simp [OffPolicy]
  · have hn : ∀ r ∈ enrolledIssuerLog I k Q (eligibleVectors signedIndex values), r.domain ≠ domain := by
      intro r hr
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact Ne.symm hd
    exact ⟨fun _ => Or.inl hd, fun _ ⟨r, hr, hdom, _⟩ => hn r hr hdom⟩

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Every off-policy signature target is absent even after new physical
issuances during the replay. Only successful replies enter the real log. -/
theorem offPolicy_fresh_fullLog (k : I.K) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (values : List Nat) (log : IssuedVectors L) (domain : BLSScalar) (m : Fin L → BLSScalar)
    (valid : ∀ v ∈ log, matchesIssuedDeviceValues signedIndex values v = true)
    (bad : OffPolicy (I := I) k signedIndex values domain m) :
    ¬ ∃ r ∈ enrolledIssuerLog I k Q log, r.domain = domain ∧ r.messages = m := by
  rintro ⟨r, hr, hd, hm⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  rcases bad with bad | bad
  · exact bad hd.symm
  · change v = m at hm
    exact Bool.noConfusion (bad.symm.trans (hm ▸ valid v hv))

/-- Only the actual extracted signature, its domain, and its designated
limbs are inspected when attributing a device authentication break. -/
def offPolicyAuthenticationBad (k : I.K) (signedIndex : Fin limbs → Fin L) (values : List Nat)
    (o : Output) (replay : ReplayProof) : Prop :=
  selectedSigningBreak device scalar p256_order_annihilates messageHash pg GT HT ok core plugins k o replay ∨
    ∃ ops m A e, (X).coreRes o (replay 0) = .sig ops m A e ∧
      SigEq core.sg (core.domain ((scalar 0).statement o.1)) (I.sk k) m A e ∧
      OffPolicy (I := I) k signedIndex values (core.domain ((scalar 0).statement o.1)) m

theorem policyAuthenticationBad_iff (k : I.K) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (values : List Nat) (o : Output) (replay : ReplayProof) :
    AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k
      (enrolledIssuerLog I k Q (eligibleVectors signedIndex values)) o replay ↔
      offPolicyAuthenticationBad device scalar messageHash pg GT HT ok core plugins k signedIndex values o replay := by
  simp only [AuthenticationBad, PresentationUnissuedCore, offPolicyAuthenticationBad, eligibleLog_absence]

end DeviceBinding.CanonicalFourSlot
