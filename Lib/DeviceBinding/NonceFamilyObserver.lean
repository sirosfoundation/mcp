-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NonceFamilyRawReadback
import DeviceBinding.AcceptedDigestTail

namespace DeviceBinding

open OracleComp Socket CanonicalFourSlot

variable {G1 Tom Raw Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} {pg : PedGens G1}

private def scalarPortOnRaw (port : ScalarVerifierPort Out) (read : Raw → Out) :
    ScalarVerifierPort Raw where
  Stmt := port.Stmt
  Proof := port.Proof
  Commit := port.Commit
  fs := port.fs
  statement := port.statement ∘ read
  proof := port.proof ∘ read
  payload := port.payload
  payload_inj := port.payload_inj

/-- Use the same verifier on the decoded value of a retained raw output. -/
def CanonicalFourSlot.PreNonceVerifier.onRaw (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (read : Raw → Out) :
    PreNonceVerifier G1 Tom Raw limbs coreCount L cfg I pg where
  codec := v.codec
  device := ⟨v.device.statement ∘ read, v.device.first ∘ read, v.device.response ∘ read⟩
  scalar i := scalarPortOnRaw (v.scalar i) read
  core := ⟨v.core.sg, v.core.commitments, v.core.committedIndexes, v.core.disclosed, v.core.domain,
    v.core.pk, v.core.extract, v.core.sound⟩
  plugins i := ⟨(v.plugins i).meaning, (v.plugins i).extract, (v.plugins i).sound, (v.plugins i).wire ∘ read⟩
  ok := v.ok ∘ read

namespace InnerDigestNative

/-- Keep each actual public reply, changing only the output representation. -/
def Observation.onRead {reps : Nat} (obs : Observation Raw limbs reps) (read : Raw → Out) :
    Observation Out limbs reps :=
  ⟨read obs.output, obs.scalars, obs.inner, obs.binding, obs.words⟩

/-- Keep the caches, original physical responses and original signing log. -/
def Trace.onRead {reps : Nat} (trace : Trace Raw limbs reps) (read : Raw → Out) : Trace Out limbs reps :=
  ((trace.1.1.onRead read, trace.1.2), trace.2)

/-- Running the actual observer before or after decoding gives the same
    query program. Mapping the result keeps the replies returned by that run. -/
theorem withVerifier_onRead {reps : Nat} (P : OracleComp (Source limbs reps) Raw) (read : Raw → Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    (fun obs => Observation.onRead obs read) <$>
      withVerifier P (fun i => scalarKey i ∘ read) (message ∘ read) (tail ∘ read) =
    withVerifier (read <$> P) scalarKey message tail := by
  simp only [withVerifier, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
    Observation.onRead]

end InnerDigestNative

namespace CanonicalFourSlot

omit [AddCommGroup Tom] [Module TomScalar Tom] in
def ParsedBindingTail.onRaw {v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg}
    (parsed : ParsedBindingTail pg v) (read : Raw → Out) :
    ParsedBindingTail pg (v.onRaw read) where
  tail := parsed.tail ∘ read
  sameBytes raw := parsed.sameBytes (read raw)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Each slot still reads the same public key, including both byte preimages of
    the logical device key. -/
theorem nativeKeys_onRaw (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Out) (raw : Raw) (i : Fin 4) :
    keys (v.onRaw read).codec (v.onRaw read).scalar (v.onRaw read).device i raw =
      keys v.codec v.scalar v.device i (read raw) := by
  fin_cases i <;> rfl

/-- The full registered score is identical on the same replies, original
    physical log and sampled nonce. This equality keeps every slot test. -/
theorem innerScore_onRaw (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Out) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (trace : InnerDigestNative.Trace Raw limbs cfg.reps) :
    innerScore (profile := profile) pg GT HT (v.onRaw read) valid k schemaWidth nonce trace =
      innerScore (profile := profile) pg GT HT v valid k schemaWidth nonce (trace.onRead read) := by
  unfold innerScore nativeAccepts
  congr 1

/-- This is the full original score when the observer returns its raw output
    and the signing pass returns its physical signing log. -/
theorem registeredScore_onRaw (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Out) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray)
    (obs : InnerDigestNative.Observation Raw limbs cfg.reps) (log : Signing.Log P256Scalar ByteArray) :
    innerScore (profile := profile) pg GT HT (v.onRaw read) valid k schemaWidth nonce
      ((obs, (fun _ => none, fun _ => none)), (0, log)) =
    innerScore (profile := profile) pg GT HT v valid k schemaWidth nonce
      ((obs.onRead read, (fun _ => none, fun _ => none)), (0, log)) :=
  innerScore_onRaw (profile := profile) v read GT HT valid k schemaWidth nonce _

end CanonicalFourSlot

namespace AcceptedTranscript

/-- Instantiate the full-score port on the common raw bytes at every nonce.
    The supplied family can keep the original scalar and plugin ports. -/
noncomputable def nonceFamilyVerifier {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) {I : Issuer BLSScalar BlsG1 L}
    (verifier : (n : AnnexVerifierNonce) →
      PreNonceVerifier BlsG1 TomPoint (BbsEphOutput (registration.atNonce n).native)
        limbs coreCount L base.transfer I base.pedersen)
    (n : AnnexVerifierNonce) :
    PreNonceVerifier BlsG1 TomPoint (NonceFamilyRawOutput registration)
      limbs coreCount L base.transfer I base.pedersen :=
  (verifier n).onRaw (nonceFamily_readAt registration preparation n)

section ConcreteBindingTail

variable {limbs coreCount L : Nat} (r : BbsEphRequest limbs coreCount L)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput r))
variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → r.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) r.pedersen)
variable (outsideChecks : BbsEphOutput r → Bool)

/-- Recover the fixed-width binding input from the actual registered EPH
    reader. The exact bytes are available for the observer before scoring. -/
noncomputable def bbsEphPreNonceVerifier_parsedTail :
    ParsedBindingTail r.pedersen
      (bbsEphPreNonceVerifier r pairing bp2 otherScalar issuer honestKey nondegenerate otherPlugins outsideChecks) where
  tail o := (wireTail_digest_preimage (r.codec.first_decodes (bbsEphDevicePort r |>.first o))).exists.choose
  sameBytes o :=
    (wireTail_digest_preimage (r.codec.first_decodes (bbsEphDevicePort r |>.first o))).exists.choose_spec

end ConcreteBindingTail

end AcceptedTranscript
end DeviceBinding
