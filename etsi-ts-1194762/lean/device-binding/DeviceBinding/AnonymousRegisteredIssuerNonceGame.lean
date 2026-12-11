-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerSuffix
import DeviceBinding.AnonymousRegisteredIssuerGameBridge

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning RegisteredIssuer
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

/-- The nonce-bearing setup paired with precisely its successful BBS signing
vectors, which remain inside the retained issuance records. -/
def keyedCapturedSummary (captured : KCaptured) : KCaptured × List (Fin L → BLSScalar) :=
  (captured, match captured.1 with
    | none => []
    | some ((_,ctx),_) => successfulVectors ctx.registry schema ctx.issued)

/-- The recorded keyed setup and the actual BBS signing-game prefix agree
jointly on the nonce, issuer key, public read log, and successful sign log. -/
theorem registeredSetupKeyedRecorded_signGame_joint (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    keyedCapturedSummary base I schema <$>
        fixedPublic sha shake (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) =ᵈ
      (do let k ← I.keyGen
          let z ← (simulateQ (signImpl I k)
            ((simulateQ (recordIssuerFixed (G1 := BlsG1) (L := L) sha shake)
              (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run [])).run []
          match z.1.1 with
          | none => pure ((none,z.1.2),z.2)
          | some ctx => do
            let nonce ← ($ᵗ Nonce)
            pure ((some ((k,ctx),nonce),z.1.2),z.2)) := by
  rw [registeredSetupKeyedRecorded_fixed_after]
  let finish : (Option (I.K × Ctx) × List (Fin L → BLSScalar)) × List PrefixHashRead →
      ProbComp (KCaptured × List (Fin L → BLSScalar)) := fun z =>
    match z.1.1 with
    | none => pure ((none,z.2),z.1.2)
    | some item => do
      let nonce ← ($ᵗ Nonce)
      pure ((some (item,nonce),z.2),z.1.2)
  have hprefix : keyedCapturedSummary base I schema <$> (do
      let (prepared,reads) ← fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub))
      match prepared with
      | none => pure (none,reads)
      | some item => do
        let nonce ← ($ᵗ Nonce)
        pure (some (item,nonce),reads)) =
      (do
        let z ← ((fun (x : Option (I.K × Ctx) × List PrefixHashRead) =>
          (keyedIssueSummary I schema x.1,x.2)) <$>
          fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub)))
        finish z) := by
    simp only [map_bind, bind_map_left]
    apply bind_congr
    rintro ⟨prepared,reads⟩
    cases prepared with
    | none => simp [finish, keyedCapturedSummary, keyedIssueSummary]
    | some item =>
      simp only [map_bind]
      apply bind_congr
      intro nonce
      simp [finish, keyedCapturedSummary, keyedIssueSummary]
  change (keyedCapturedSummary base I schema <$> (do
      let (prepared,reads) ← fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub))
      match prepared with
      | none => pure (none,reads)
      | some item => do
        let nonce ← ($ᵗ Nonce)
        pure (some (item,nonce),reads))) =ᵈ _
  rw [hprefix]
  have law := (publicPrefixKeyed_recorded_signGame_joint I schema choose pre pub sha shake).bind_left finish
  apply law.trans
  simp only [bind_assoc, bind_map_left]
  apply _root_.EvalDistEq.bind_right
  intro k
  apply _root_.EvalDistEq.bind_right
  rintro ⟨⟨ctx,reads⟩,signlog⟩
  cases ctx <;> rfl

end DeviceBinding.AnonymousEnrollment.Search
