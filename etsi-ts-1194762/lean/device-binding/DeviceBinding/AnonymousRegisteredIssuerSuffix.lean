-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerRecorded
import DeviceBinding.AnonymousRegisteredEvidenceKeyed

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open RegisteredIssuer
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead

/-- The nonce is sampled after the entire recorded keyed prefix at fixed
public tables, with no second registration or issuance run. -/
theorem registeredSetupKeyedRecorded_fixed_after (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) =
      (do let (prepared,reads) ← fixedPublic sha shake
            (recordPrefix (publicPrefixKeyed I schema choose pre pub))
          match prepared with
          | none => pure (none,reads)
          | some item => do
            let nonce ← ($ᵗ Nonce)
            pure (some (item,nonce),reads)) := by
  unfold registeredSetupKeyedRecorded
  rw [fixedPublic_bind]
  apply bind_congr
  rintro ⟨prepared,reads⟩
  cases prepared with
  | none => simp [fixedPublic, fixedMixedShake]
  | some item =>
    simp only [fixedPublic_bind, fixedPublic_coins]
    apply bind_congr
    intro nonce
    simp [fixedPublic, fixedMixedShake]


/-- The nonce-bearing recorded setup is exactly the BBS challenger prefix
with one independent nonce drawn after successful registration and issuance. -/
theorem registeredSetupKeyedRecorded_challenger (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) =ᵈ
      (do let k ← I.keyGen
          let z ← fixedPublic sha shake (recordPrefix
            ((simulateQ (issueChallenger I k)
              (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run []))
          match z.1.1 with
          | none => pure (none,z.2)
          | some ctx => do
            let nonce ← ($ᵗ Nonce)
            pure (some ((k,ctx),nonce),z.2)) := by
  rw [registeredSetupKeyedRecorded_fixed_after]
  let finish : Option (I.K × Ctx) × List PrefixHashRead → ProbComp KCaptured := fun z =>
    match z.1 with
    | none => pure (none,z.2)
    | some item => do
      let nonce ← ($ᵗ Nonce)
      pure (some (item,nonce),z.2)
  have law := (RegisteredIssuer.publicPrefixKeyed_recorded_challenger I schema choose pre pub sha shake).bind_left finish
  apply law.trans
  simp only [bind_assoc, bind_map_left]
  apply _root_.EvalDistEq.bind_right
  intro k
  apply _root_.EvalDistEq.bind_right
  rintro ⟨⟨ctx,history⟩,reads⟩
  cases ctx <;> rfl

end DeviceBinding.AnonymousEnrollment.Search
