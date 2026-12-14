-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import HonestFourPublicCheck

namespace DeviceBinding.AcceptedTranscript.G2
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

/-- The prefilled public table is unchanged on every path. A non-aborting
registered execution on that table returns one set of bytes with all four
actual public checks, even when the cells used by different slots coincide. -/
theorem real_public_return
    (hd : h.deviceContext.digest = digest) (reg : HolderRegistration h ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (a : h.Output) (finish : h.Cache)
    (ret : (some a,finish) ∈ support ((registeredReal h).run table)) :
    finish = table ∧ ∃ env input o, frameHolderOutput h ctx a = some (env,input) ∧
      readRegisteredWireOutput B h.dateCfg h.pseudonymCfg digest ctx.request env input = some o ∧
      ∀ i, publicCheckAt (profile := .sharedBit) B h.dateCfg h.pseudonymCfg digest pairing bp shake fits i o := by
  have stay : finish = table := by
    funext j
    exact registeredReal_preserves_prior h table ret j
      (publicWord (profile := .sharedBit) B digest shake fits j) rfl
  subst finish
  refine ⟨rfl,?_⟩
  have hc := (Set.ext_iff.mp (support_eq_of_evalDistEq (registeredReal_eq_fixedDateMixture h table)) (some a,table)).mp ret
  obtain ⟨t,_,got⟩ := (mem_support_bind_iff _ _ _).mp hc
  let htape := { h with dateTape := t }
  have regT : HolderRegistration htape ctx bp digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have widths := holderWireBounds_of_disclosureWidth htape ctx bp digest regT raw
  obtain ⟨b,d,p,v⟩ := a
  obtain ⟨env,input,emit,ver⟩ := fourEntryHolder_frame_reverifies htape ctx bp digest pairing regT
    widths x validT table table b d p v (fourEntryHolderWideBbs_support_subset htape table got)
  have he : htape.deviceContext.digest = digest := hd
  rw [he] at ver
  cases parsed : readRegisteredWireOutput B h.dateCfg h.pseudonymCfg digest ctx.request env input with
  | none =>
    change (verifyHonestWire (profile := .sharedBit) (base := B) (date := h.dateCfg) (pm := h.pseudonymCfg)
      digest pairing bp (deviceSignatureRepresentative ∘ digest) ctx.request env input).run table = pure (true, table) at ver
    simp [verifyHonestWire,parsed] at ver
  | some o =>
    exact ⟨env,input,o,emit,parsed,(verify_public digest pairing bp shake fits ctx.request env input o parsed).mp ver⟩
end DeviceBinding.AcceptedTranscript.G2
