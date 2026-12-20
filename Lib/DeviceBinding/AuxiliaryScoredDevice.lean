-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalRound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

noncomputable def deviceBody (o : Out) : ParsedDeviceBody G1 Tom limbs cfg.reps :=
  ⟨v.codec.nativeFirst (v.device.statement o) (v.device.first o), v.device.response o⟩

theorem registered_scored_device (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (o : Obs) (log : SigningLog)
    (scored : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (o,log) = true) :
    nativeDeviceChecks p256_order_annihilates (fun _ => InnerDigestSigning.p256Representative o.inner) pg GT HT
      (v.codec.nativeStatement (v.device.statement o.output) cfg.bx)
      (deviceBody pg v o.output, (o.binding,observationWords profile (valid.challengeMax.trans (by decide)) o)) := by
  classical
  unfold registeredScore innerScore nativeAccepts at scored
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp scored).2
  have last := all (Fin.last 3) (List.mem_finRange _)
  simp only [nativeCheckAt, Fin.lastCases_last] at last
  exact of_decide_eq_true last

/-- Agreement at the signed message suffices to transport the selected
device equations to the physical verifier's hash. Other oracle inputs can
differ on this auxiliary run. -/
theorem scored_device_at_hash (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (o : Obs) (log : SigningLog)
    (scored : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (o,log) = true)
    (hash : ByteArray → P256Scalar)
    (same : InnerDigestSigning.p256Representative o.inner = hash (innerMessage pg v o.output)) :
    nativeDeviceChecks p256_order_annihilates hash pg GT HT
      (v.codec.nativeStatement (v.device.statement o.output) cfg.bx)
      (deviceBody pg v o.output, (o.binding,observationWords profile (valid.challengeMax.trans (by decide)) o)) :=
  (nativeDeviceChecks_congr_hash p256_order_annihilates pg GT HT _ _ _ _ same).mp
    (registered_scored_device (profile := profile) pg v GT HT valid k schemaWidth nonce o log scored)

/-- The selected, canonically framed signing message lies outside every
auxiliary-table partition, for every world. This is a property of the
verifier's message; it imposes no restriction on the signer's interface. -/
theorem world_device_message {n m : Nat} (fits : n*m ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World n m) (s nonce holderNonce : ByteArray) (hn : 16 ≤ nonce.size) (hh : 32 ≤ holderNonce.size) :
    sha outside w (deviceMessageAddress s nonce holderNonce) = outside (deviceMessageAddress s nonce holderNonce) := by
  let msg := deviceMessageAddress s nonce holderNonce
  have miss (dst : ByteArray) (known : dst ∈ publicXmdTags) : AuxiliaryXmd.readFirst dst msg = none := by
    cases h : AuxiliaryXmd.readFirst dst msg with
    | none => rfl
    | some d => exact (deviceMessage_ne_xmdBlock s nonce holderNonce hn hh d.val 1 dst known
        ((AuxiliaryXmd.readFirst_spec dst msg d).mp h)).elim
  rw [sha,AuxiliaryTransfer.joined_device_message fits]
  change AuxiliaryXmd.joinFirst _ _ _ msg = _
  simp only [AuxiliaryXmd.joinFirst,miss _ (by decide : deviceFieldDST 2 ∈ publicXmdTags),
    miss _ (by decide : deviceFieldDST 1 ∈ publicXmdTags)]
  rfl

/-- Every scored, properly framed observation in a supported registered run
provides the device equations with one common verifier message hash across
all auxiliary worlds, for either profile and any physical SHAKE reply. -/
theorem supported_scored_at_common_hash (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (w : World limbs cfg.reps) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (replay : Bool) :
    let trace := if replay then (F w).1.2 else (F w).1.1
    let o := trace.1
    (∃ s n hn, innerMessage pg v o.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
    registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce trace = true →
    nativeDeviceChecks p256_order_annihilates (InnerDigestSigning.p256Representative ∘ outside) pg GT HT
      (v.codec.nativeStatement (v.device.statement o.output) cfg.bx)
      (deviceBody pg v o.output,(o.binding,observationWords profile (valid.challengeMax.trans (by decide)) o)) := by
  intro trace o framed scored
  obtain ⟨s,n,hn,shape,nsize,hsize⟩ := framed
  have both := supported_observations (profile := profile) pg v outside secret outsideShake x parsed wallet log F w supported
  have digest : o.inner = sha outside w (innerMessage pg v o.output) := by
    cases replay
    · exact congrArg InnerDigestNative.Observation.inner both.1
    · exact congrArg InnerDigestNative.Observation.inner both.2
  apply scored_device_at_hash (profile := profile) pg v GT HT valid k schemaWidth nonce o trace.2 scored
  simp only [Function.comp_apply,digest,shape,world_device_message indexFits outside w s n hn nsize hsize]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
