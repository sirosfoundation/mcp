-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestFourSource

namespace DeviceBinding.AcceptedTranscript.G2
open AnonymousEnrollment.Search.Runtime AnonymousEnrollment.Search.Runtime.HonestSource AnonymousEnrollment SharedShaReplay.AuxiliaryCommon
open G9 CanonicalFourSlot Socket OracleComp OracleSpec G1 SharedShaReplay SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)
variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (bp : BlsG2) (digest : ByteArray → BindingDigest)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
variable (shake : ByteArray → Prefix128) (fits : cfg.bc ≤ 384)
local notation "B" => holderVerifierBase cfg base
local notation "table" => publicCache (base := B) digest shake fits Profile.sharedBit
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey ((holderVerifierBase cfg base).issuerSetup bp))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey ((holderVerifierBase cfg base).issuerSetup bp)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp = 0 → x = 0)



variable (req : ByteArray → AnnexPresentationRequest)
local notation "plan" => planOf [config ctx] base.scope.pluginIds
local notation "src" => source B h.dateCfg h.pseudonymCfg pairing bp keyGen key sign issuer point
  nondegenerate fits [config ctx] req

/-- Score only the emitted presentation on the registered ports. The
holder's copy of the envelope is discarded. -/
noncomputable def retainedScore (wire : ByteArray) :=
  retainedReadAt (registeredMode1Reader B (fun _ _ => req) (fullEnvelope B [config ctx] plan src))
    digest shake .sharedBit (B).scope.issuerKey ctx.request.nonce wire

theorem real_retained
    (hd : h.deviceContext.digest = digest) (reg : HolderRegistration h ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (good : (config ctx).check = true)
    (mapping : Mapped B h.dateCfg h.pseudonymCfg digest ctx)
    (request : req ctx.request.nonce = ctx.request)
    (a : h.Output) (finish : h.Cache)
    (ret : (some a,finish) ∈ support ((registeredReal h).run table)) :
    finish = table ∧ ∃ env input,
      frameHolderOutput h ctx a = some (env,input) ∧
      (retainedScore h ctx bp digest pairing shake fits keyGen key sign issuer point nondegenerate req input).isSome = true := by
  obtain ⟨stable,env,input,o,emit,read,pass⟩ :=
    real_public_return h ctx bp digest pairing shake fits hd reg raw x valid a finish ret
  obtain ⟨w,emit'⟩ := registeredReal_wire h ctx bp digest pairing reg raw x valid table finish a ret
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (emit.symm.trans emit'))
  refine ⟨stable,_,_,emit,?_⟩
  apply source_pass (profile := .sharedBit) B h.dateCfg h.pseudonymCfg pairing bp keyGen key sign
    issuer point nondegenerate fits [config ctx] req digest shake ctx.request.nonce w.presentation
    (B).scope.issuerKey rfl (by rw [request]) w.envelope
    (rebuilt_wire B h.dateCfg h.pseudonymCfg digest shake ctx w good mapping) o _ pass
  rw [request]
  exact read
end DeviceBinding.AcceptedTranscript.G2
