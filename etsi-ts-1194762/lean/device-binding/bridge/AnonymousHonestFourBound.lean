-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestFourReturn
import HonestFourBbsPhysical
import HonestFourBbsPrefix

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

open SharedShaReplay.AuxiliaryTransfer BbsMarginal ENNReal
open scoped Classical
noncomputable section
local notation "Count" => h.deviceContext.stmt.commitments.length
variable (keys : Finset ByteArray)
local notation "Draw" => BbsWorldDraw Count cfg.reps keys
variable (init : SharedShaXmd.Cache)
variable (G : BbsWorldDraw h.deviceContext.stmt.commitments.length cfg.reps keys → ByteArray → Prefix128)
local notation "D" => (h.issued.core.points h.request.pedersen)
local notation "H" => extendSHA h keys init

theorem registration_reuse (reg : HolderRegistration h ctx bp digest)
    (sch : init (registeredSchemaAddress base.scope.issuerSchema) =
      some (digest (registeredSchemaAddress base.scope.issuerSchema)))
    (env : init (bytes (ctx.envelope D)) = some (digest (bytes (ctx.envelope D))))
    (a : Draw) : HolderRegistration (withDigest h (H a)) ctx bp (H a) := by
  refine ⟨?_,reg.request,reg.disclosures,reg.hiddenCount,reg.disclosedWidth,reg.pairingBase,
    reg.issuer,reg.generators,reg.domainRead,reg.nonce,?_,reg.deviceCodec,reg.deviceY0,
    reg.deviceY1,reg.deviceGT,reg.deviceHT,reg.deviceGTNonzero,reg.limbBits,reg.allowedWidth,
    reg.validTransfer,reg.deviceCount,reg.deviceCommitments,reg.deviceMessage⟩
  · simpa only [NamesSchema,schemaReplyBytes,extendSHA,sch,Option.getD_some] using reg.schema
  · change h.digest = H a (bytes (ctx.envelope D))
    rw [extendSHA,env]
    exact reg.envelopeDigest

/-- Only emitted bytes reach the reader. Both abort and rejection count. -/
def failed (out : Option h.Output) : Prop :=
  match out.bind (frameHolderOutput h ctx) with
  | none => True
  | some (_,input) => (retainedScore h ctx bp digest pairing shake fits keyGen key sign issuer point
      nondegenerate req input).isSome ≠ true

def trial : ProbComp (Draw × (Option h.Output × h.Cache)) :=
  ($ᵗ Draw) >>= fun a =>
    (fun z => (a,z)) <$> (registeredReal (withDigest h (H a))).run
      (publicCache (base := B) (H a) (G a) fits Profile.sharedBit)

local notation "Bad" => (fun a out => failed h ctx bp (H a) pairing (G a) fits keyGen key sign issuer point nondegenerate req out)
theorem physical_failure_le (reg : HolderRegistration h ctx bp digest)
    (sch : init (registeredSchemaAddress base.scope.issuerSchema) =
      some (digest (registeredSchemaAddress base.scope.issuerSchema)))
    (env : init (bytes (ctx.envelope D)) = some (digest (bytes (ctx.envelope D))))
    (hidden : ctx.disclosedBytes = []) (blank : ctx.disclosed = [])
    (good : (config ctx).check = true) (request : req ctx.request.nonce = ctx.request)
    (cells : Count * cfg.reps ≤ 65536) (free : HonestPrefix.Free init)
    (cover : ∀ c, AllQueriesSatisfy (HonestXmd.tripleRead (firstPayload h c) bbsTag) (· ∈ keys))
    (x : BLSScalar) (ad : h.Admitted x) (δ : ℝ≥0∞) :
    Pr{let z ← trial h fits keys init G (base := base)}[Bad z.1 z.2.1] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N +
      Pr{let a ← ($ᵗ Draw)}[¬ TailOK h (H a) δ] + remainingLoss h δ := by
  refine le_trans ?_ (physical_abort h fits keys init G (base := base) cells free.1 free.2 cover x ad δ)
  unfold trial
  apply prEvent_bind_mono_of_forall_le
  intro a
  erw [prEvent_map]
  apply prEvent_mono_of_support
  rintro ⟨_ | out,finish⟩ ret bad
  · rfl
  · have registration := registration_reuse h ctx bp digest keys init reg sch env a
    have mapping : Mapped B h.dateCfg h.pseudonymCfg (H a) ctx := by
      simp only [Mapped,row,hidden,blank,List.map_nil]
    have raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096 := by simp [hidden]
    obtain ⟨_,env',input,emit,pass⟩ := real_retained (withDigest h (H a)) ctx bp (H a)
      pairing (G a) fits keyGen key sign issuer point nondegenerate req rfl registration raw x
      (admittedAt h (H a) x ad) good mapping request out finish ret
    change frameHolderOutput h ctx out = some (env',input) at emit
    change Bad a (some out) at bad
    simp only [failed,Option.bind_some,emit,ne_eq] at bad
    exact (bad pass).elim

end
end DeviceBinding.AcceptedTranscript.G2
