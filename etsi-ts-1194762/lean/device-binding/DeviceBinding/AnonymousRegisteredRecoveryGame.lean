-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedAccountability
import DeviceBinding.AnonymousRegisteredOriginalMarginal

namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning OracleComp OracleSpec AcceptedTranscript Rewinding
set_option maxHeartbeats 1500000
variable {L limbs N width honest controlled : Nat} {Nonce State G1 PK : Type}

/-- Encode the sampled nonce with the same byte map the registered verifier
read. All original issuance records, signing histories and wire bytes are retained. -/
def byteOriginal {schema : Schema L width limbs} (encode : Nonce → ByteArray)
    (o : Original schema PK Nonce G1 honest controlled) : Original schema PK ByteArray G1 honest controlled :=
  ⟨o.registry,o.issued,o.issuerKey,o.issuerDomain,o.profile,encode o.nonce,o.presentation,o.accepted,o.originalLogs⟩

theorem byteOriginal_explains {schema : Schema L width limbs} [AddCommGroup G1] [Module BLSScalar G1]
    (pg : PedGens G1) (encode : Nonce → ByteArray) (o : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (w : Recovery L limbs) (entry : Issuance o.registry schema) :
    Explains pg (byteOriginal encode o) accepted w entry ↔ Explains pg o accepted w entry := by
  constructor <;> intro h <;> exact ⟨h.retained,h.domain,h.signedIndexes,h.issued,h.issuedDomain,h.fullVector,h.opens,h.signature⟩

theorem byteOriginal_failure {schema : Schema L width limbs} [AddCommGroup G1] [Module BLSScalar G1]
    (pg : PedGens G1) (encode : Nonce → ByteArray) (o : Original schema PK Nonce G1 honest controlled)
    (result : Option (Recovery L limbs)) :
    AccountabilityFailure pg (byteOriginal encode o) result ↔ AccountabilityFailure pg o result := by
  have ex (w : Recovery L limbs) : Explained pg (byteOriginal encode o) w ↔ Explained pg o w := by
    constructor
    · rintro ⟨a,e,h⟩
      exact ⟨a,e,(byteOriginal_explains pg encode o a w e).mp h⟩
    · rintro ⟨a,e,h⟩
      exact ⟨a,e,(byteOriginal_explains pg encode o a w e).mpr h⟩
  have fresh (w : Recovery L limbs) :
      RecoveredHonestFresh pg (byteOriginal encode o) w ↔ RecoveredHonestFresh pg o w := by
    constructor
    · rintro ⟨a,e,i,h,who,ok⟩
      exact ⟨a,e,i,(byteOriginal_explains pg encode o a w e).mp h,who,ok⟩
    · rintro ⟨a,e,i,h,who,ok⟩
      exact ⟨a,e,i,(byteOriginal_explains pg encode o a w e).mpr h,who,ok⟩
  simp only [AccountabilityFailure, RecoveryMiss, ex, fresh]
  rfl

variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

structure ReturnedAccountability (schema : Schema L width limbs) (PK Nonce : Type) (honest controlled : Nat) where
  original : Original schema PK Nonce BlsG1 honest controlled
  returned : Option (Issuance original.registry schema × Recovery L limbs)

/-- Search the actual registered rows and retain both the picked issuance and the
returned signature. An unsuccessful search leaves the accepted original intact. -/
noncomputable def registeredAccountabilityOutput (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (e : RegisteredEvidence schema base I.PK Nonce honest controlled) :
    ReturnedAccountability schema I.PK Nonce honest controlled :=
  let n := encode e.original.nonce
  let picked := pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
    (check e.original.issuerKey n) S T U V e.rows
  ⟨e.original,picked.bind (selectedRecovery base I v p valid (byteOriginal encode e.original))⟩

/-- The measured event includes every accepted original lacking a valid
returned explanation, and every explained honest enrollment fresh in its own
original signing history. Duplicate-registry aborts and verifier rejects are retained in the sample. -/
def ReturnedAccountability.failure (r : ReturnedAccountability schema I.PK Nonce honest controlled) :=
  AccountabilityFailure base.pedersen r.original (r.returned.map Prod.snd)

variable [SampleableType Nonce]
noncomputable def registeredAccountabilityGame (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    ProbComp (Option (ReturnedAccountability schema I.PK Nonce honest controlled)) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    ((fun z : Option (RegisteredEvidence schema base I.PK Nonce honest controlled) × Logs honest => z.1.map (registeredAccountabilityOutput base I v schema encode p valid S T U V check)) <$>
      MultiUser.run keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V
        (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)

theorem registeredAccountabilityGame_original (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    ((Option.map ReturnedAccountability.original) <$> registeredAccountabilityGame base I v parsed req full schema
      choose pre wallet encode p valid S T U V check) =ᵈ
      runOriginal I schema p (encodedRegisteredReader base I encode req full) choose pre wallet := by
  apply EvalDistEq.trans _ (registeredReplayClient_original base I v parsed req full schema choose pre wallet encode p S T U V)
  unfold registeredAccountabilityGame
  simp only [map_bind,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro keys
  apply Eq.subst (motive := fun Q => _ =ᵈ Q) _ EvalDistEq.rfl
  congr 1
  funext z
  cases z.1.1 <;> rfl

end DeviceBinding.AnonymousEnrollment.Search
