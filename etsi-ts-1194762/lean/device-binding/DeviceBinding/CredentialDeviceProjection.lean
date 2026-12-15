-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceWriter

/-! # Projecting one shared preparation into the registered reader -/

namespace DeviceBinding.AcceptedTranscript.G1.PreparedSource

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {cfg : TransferConfig}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
open BbsVectorPrivacy
set_option maxHeartbeats 2600000

theorem afterPreparation (h : FourEntryHolderConfig L N U k TomPoint cfg)
    {base : BbsEphRequest limbs N L} (count : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (reg : registrationAtLimbCount (h := h) count ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x)
    (env : Octets) (input : ByteArray)
    (o : RegisteredWireOutput (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg digest)
    (parsed : readRegisteredWireOutput (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg
      digest ctx.request env input = some o)
    (z : WireObservation limbs cfg)
    (hz : z ∈ support (wireProjection ctx h.pseudonymStatement.nym count <$>
      (registeredReal h).run (fun _ => none)))
    (framed : z.1 = some (env,input)) :
    o.request.nonce = ctx.request.nonce ∧
    (BbsPortStatement.ofNative L N o.output.bbs.statement).commitments =
      h.issued.core.points h.request.pedersen := by
  subst limbs
  erw [support_map] at hz
  obtain ⟨⟨_ | ⟨b,d,p,v⟩,cache⟩,hs,rfl⟩ := hz
  · cases framed
  erw [support_eq_of_evalDistEq (registeredReal_eq_fixedDateMixture h (fun _ => none)),mem_support_bind_iff] at hs
  obtain ⟨t,_,hs⟩ := hs
  let htape := { h with dateTape := t }
  change HolderRegistration h ctx bp digest at reg
  have regT : HolderRegistration htape ctx bp digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have bounds := holderWireBounds_of_disclosureWidth htape ctx bp digest regT raw
  obtain ⟨env',input',o',hf,hp,hn,points⟩ :=
    fourEntryHolder_actualOpenings htape ctx bp digest pairing regT bounds x validT _ cache b d p v
      (fourEntryHolderWideBbs_support_subset htape _ hs)
  change frameHolderOutput htape ctx (b,d,p,v) = some (env,input) at framed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (framed.symm.trans hf))
  have eq : o = o' := Option.some.inj (parsed.symm.trans hp)
  subst o'
  exact ⟨hn,points⟩

end DeviceBinding.AcceptedTranscript.G1.PreparedSource
