-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAccountabilityResidual
import DeviceBinding.AnonymousRegisteredUnexplainedBound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot
  AuxiliaryXmd AuxiliaryTrials AcceptedTranscript
variable {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type} [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget]

/-- The same configured family with its issuer key law replaced by one
fixed key. Public keys, secrets, domains and signing are unchanged. -/
def withKey (family : ConfiguredRawFamily base template Nonce K PairingTarget) (k : K) :
    ConfiguredRawFamily base template Nonce K PairingTarget :=
  { family with keyGen := pure k }

variable (family : ConfiguredRawFamily base template Nonce K PairingTarget) (k : K)

@[simp] theorem withKey_keyGen : (family.withKey k).keyGen = pure k := rfl
@[simp] theorem withKey_key : (family.withKey k).key = family.key := rfl
@[simp] theorem withKey_sign : (family.withKey k).sign = family.sign := rfl
@[simp] theorem withKey_bp2 : (family.withKey k).bp2 = family.bp2 := rfl
@[simp] theorem withKey_pairing : (family.withKey k).pairing = family.pairing := rfl
@[simp] theorem withKey_nonce : (family.withKey k).nonce = family.nonce := rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs)
variable (encode : Nonce → AnnexVerifierNonce)

local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
  (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

/-- The rows picked by the frozen output and the three observations parsed
from them: the original, its SHAKE sibling and its BBS sibling. -/
def PickedObservations (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs) : Prop :=
  pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z ∧
    z.original.1.parsed = some a ∧ (z.shake.bind fun leg => leg.2.1.parsed) = some b ∧
    (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs

/-- T4: the BBS extractor on the picked observations returns a core
signature under key `k` on a vector never successfully issued. -/
def UnexplainedForge (k : I.K) (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs) (accepted : RetainedAcceptance BlsG1 L limbs)
    (ops : _) (m : Fin L → BLSScalar) (A : BlsG1) (x : BLSScalar),
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
    bbsExtract base.pedersen v a ((v.scalar 0).proof bbs.output) = .sig ops m A x ∧
    UnissuedCoreForgery v.core.sg (I.sk k) (byteOriginal (fun n => (encode n).val) e.original) accepted m A x

/-- T5: the BBS extractor on the picked observations returns the secret of key `k`. -/
def UnexplainedKey (k : I.K) (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs),
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
    IssuerKeyExposure base.pedersen v k a ((v.scalar 0).proof bbs.output)

/-- T6: the BBS extractor on the picked observations returns a generator relation. -/
def UnexplainedGenRel (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs),
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
    GeneratorRelationAt base.pedersen v a ((v.scalar 0).proof bbs.output)

/-- The break alternatives on the picked rows of an evidence output split
into the three events computable from the output and key, and the three
alternatives that read public tables. -/
theorem pickedBreak_events (out : Option E × Logs honest) (e : E) (some_e : out.1 = some e)
    (z : PickedRows Row p limbs S T U V) (a : Obs) (k : I.K)
    (accepted : RetainedAcceptance BlsG1 L limbs) (ext table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z)
    (ha : z.original.1.parsed = some a)
    (broken : PickedBreak base I v parsed schema p valid S T U V (byteOriginal (fun n => (encode n).val) e.original)
      accepted k z a ext table GT HT) :
    UnexplainedForge base I v schema encode p valid S T U V check k out ∨
    UnexplainedKey base I v schema p valid S T U V check k out ∨
    UnexplainedGenRel base I v schema p valid S T U V check out ∨
    ∃ b bbs, PickedObservations base I schema p valid S T U V check e z a b bbs ∧
      let views := pickedViews base p a b z
      let proof := (v.scalar 0).proof bbs.output
      (MatchedOpeningRelation base.pedersen v (byteOriginal (fun n => (encode n).val) e.original) ext GT HT valid views proof ∨
       selectedCollision base.pedersen v (scheduledRound p) table parsed views ∨
       collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a)) := by
  obtain ⟨b,bbs,hb,hbb,body⟩ := broken
  have obs : PickedObservations base I schema p valid S T U V check e z a b bbs := ⟨picked,ha,hb,hbb⟩
  dsimp only at body
  rcases body with ⟨ops,m,A,x,ext',forge⟩ | key | gen | rest
  · exact Or.inl ⟨e,z,a,b,bbs,accepted,ops,m,A,x,some_e,obs,ext',forge⟩
  · exact Or.inr (Or.inl ⟨e,z,a,b,bbs,some_e,obs,key⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e,z,a,b,bbs,some_e,obs,gen⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b,bbs,obs,rest⟩))

end DeviceBinding.AnonymousEnrollment.Search
