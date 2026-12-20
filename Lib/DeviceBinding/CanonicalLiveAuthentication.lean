-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveAuthentication
import DeviceBinding.P256Usable
import DeviceBinding.PresentationIssuerLog

/-! # Authentication of a registered device in the typed four-slot game

The challenge interfaces here use the uniform compact answer type. The original
run and capped replay reduction both use randomized P-256 signing under one
fixed honest secret. The accepted event includes application registration,
the selected issuer key, and original-message freshness. The scope premise
covers every successful record of the issuing key in each admitted domain,
with its enrolled point and ordered device values established from successful
issuance and the EV-3 view. Other enrollments in an admitted domain need the
unrestricted issuer-log split.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Signing.Log P256Scalar ByteArray
local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

/-- The canonical logical challenge key determines the exact profile-level role. -/
theorem authentication_hashMult : HashMult S 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o, hi⟩ j ⟨o', hj⟩
  apply mixedAddress_identifies_slot i j (rolePayload scalar i o.1) (rolePayload scalar j o'.1)
  simp only [← keys_role codec scalar device, ← setting_hashOf codec scalar device
    p256_order_annihilates messageHash pg GT HT ok i o, ← setting_hashOf codec scalar device
    p256_order_annihilates messageHash pg GT HT ok j o', hi, hj]

/-- The original public target uses the canonical message bytes and the original parsed K. -/
noncomputable def authenticationTarget (o : Output) : Option (Signing.LateTarget P256Point ByteArray) :=
  some (signingTarget device o.1)

/-- The retained pair supplies the same fourth-slot signature used in the pointwise theorem. -/
noncomputable def authenticationRecover (o : Output) (π₂ : ReplayProof) : Option (Signing.Signature P256Scalar) :=
  presentationRecover device scalar messageHash pg GT HT ok core plugins (some ((o, []), π₂))

/-- The physical original run wins only on the registered application, at the selected
    issuer key, and with an unsigned original message in the original signing log. -/
def AuthenticationEligible (k : I.K) (schemaWidth : Nat) (base : LoggedOutput) : Prop :=
  PresentationRegistrationFresh device schemaWidth base ∧ core.pk ((scalar 0).statement base.1.1) = I.pk k

/-- A concrete break of the returned proofs. The cases are the selected socket breaks
    and a valid core signature absent from the complete issuing-key log. -/
def AuthenticationBad (k : I.K) (issued : List (PresentationIssuance L)) (o : Output) (π₂ : ReplayProof) : Prop :=
  selectedSigningBreak device scalar p256_order_annihilates messageHash pg GT HT ok core plugins k o π₂ ∨
    PresentationUnissuedCore device scalar messageHash pg GT HT ok core plugins k issued (o, []) π₂

/-- Default compact answer used by the bounded positional simulator. -/
noncomputable instance mixedChallengeInhabited (p : Profile) (n r b : Nat) : Inhabited (MixedChallenge p n r b) :=
  Classical.inhabited_of_nonempty (inferInstance : Nonempty (MixedChallenge p n r b))

variable [DecidableEq G1] [DecidableEq Tom]

/-- Quantitative authentication for the canonical BBS, date-range, pseudonym and
    device setting with actual P-256 signing. The four-slot budget counts
    positional challenge requests; the separate budget counts signing calls per
    pass. The denominator for the nonce-reflection term is the P-256 order
    minus nine. -/
theorem livePresentationAuthentication
    (hwired : (X).Wired) (k : I.K) (schemaWidth : Nat) (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (issued : List (PresentationIssuance L))
    (hscope : ∀ o, ok o = true → core.pk ((scalar 0).statement o) = I.pk k →
      SingleEnrollmentIssuances (codec := codec) scalar pg core enrollment issued o)
    (P : P256Point → OracleComp (Signing.WithSigner Key Answer P256Scalar ByteArray) Output)
    (q T per : Nat) (hT : 0 < T)
    (hq : IsQueryBoundP (P (secret • p256Generator)) (fun t => Signing.isChallenge t = true) q)
    (hp : IsQueryBoundP (P (secret • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let pv := P (secret • p256Generator)
    let W := AuthenticationEligible (profile := profile) device scalar pg core k schemaWidth
    let bad := AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k issued
    let target := authenticationTarget (profile := profile) device
    let recover := authenticationRecover (profile := profile) device scalar messageHash pg GT HT ok core plugins
    let verify := Signing.deviceRun p256XModOrder p256Generator messageHash secret (Signing.signingVerify S pv q W)
    let extract := Signing.deviceRun p256XModOrder p256Generator messageHash secret (Signing.signingExtract S (X).slot pv q)
    Pr{let b ← verify}[b = true] ≤ ((q + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
      Pr{let z ← extract}[Signing.pairBreak bad z.1] +
      Signing.cappedSigningAdvantage S (X).slot P p256XModOrder p256Generator messageHash secret q T fallback target recover +
      (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + (1 + (q + 4 : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  dsimp only
  have h := Signing.liveDeviceAuthentication S (X).slot P p256XModOrder p256Generator messageHash secret
    1 (fourEll profile limbs cfg.reps cfg.bc) q T per (p256Order - 9) p256Generator_ne_zero hT
    (authentication_hashMult (profile := profile) (codec := codec) device scalar messageHash pg GT HT ok)
    (fourSlotBounds profile limbs cfg.reps cfg.bc) hq hp
    (fun msg => p256_usableNonces_lower secret (messageHash msg) hnonzero) fallback
    (AuthenticationEligible (profile := profile) device scalar pg core k schemaWidth)
    (AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k issued)
    (authenticationTarget (profile := profile) device)
    (authenticationRecover (profile := profile) device scalar messageHash pg GT HT ok core plugins) ?_
  · simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using h
  · intro o π log full hok hw hpair
    have hresult := presentation_singleEnrollment_originalWin_or_break device scalar messageHash pg GT HT ok
      core plugins hwired k enrollment issued schemaWidth (o, log) π (some ((o, log), π)) log full rfl rfl hok
      hw.2 ((Signing.loggedSetting_compatPairs S (X).slot (o, log) π).mpr hpair) hw.1 (hscope o.1 hok hw.2)
    rcases hresult with hwin | hbad
    · left
      simpa only [presentationIssuerLogTarget, ite_eq_left hw.1, presentationRawTarget,
        authenticationTarget, presentationRecover, authenticationRecover, Option.bind] using hwin
    · right
      rcases hbad with ⟨base, π', heq, hbroken⟩ | ⟨base, π', heq, hforged⟩
      · cases heq
        exact Or.inl hbroken
      · cases heq
        exact Or.inr hforged

end DeviceBinding.CanonicalFourSlot
