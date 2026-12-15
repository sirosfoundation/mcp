-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourHolderIssuer

/-! # Every reached prefix has a genuine signature, singleton log and empty cache -/

namespace DeviceBinding.PSFour

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

variable {L N D k limbs : ℕ} {Msg Tom GT : Type} {cfg : TransferConfig}
variable (S : Setup L N D k limbs Msg Tom cfg)

namespace HolderPorts
open OracleComp OracleSpec
variable {profile : Profile} {Nonce : Type} (M : Fin L → Msg)
local notation "H" => Address GT L N D
local notation "A" => MixedChallenge profile limbs cfg.reps cfg.bc

variable (after : PSDate.Holder L Msg → Nonce →
    OracleComp (ProverSpec (PSFour.Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc))
      S.Packet)

variable [AddCommGroup GT] [Module BLSScalar GT] [AddCommGroup Tom] [Module TomScalar Tom]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT L N D)]
local notation "X" => S.pair (profile := profile) e
local notation "J" => S.C.toConfig.signer e base


theorem supportedStart (adm : S.C.admits M)
    {k : PS.Secret BLSScalar L} {w : PSDate.Holder L Msg}
    {σ : Cache (PSFour.Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc)}
    {log : List (Fin L → Msg)}
    (z : (k,w,σ,log) ∈ support (issuancePrefix S M after e base)) :
    k ∈ support (J).keyGen ∧ log = [M] ∧ σ = (fun _ => none) ∧
    ∃ v ∈ support ((J).draw k), w = S.C.toConfig.issuedHolder base M k v ∧
    w.record = M ∧ w.key = PS.publicKey S.C.base k ∧
    PS.verify e S.C.base w.key (S.C.encode ∘ w.record) w.signature := by
  rw [start S M after e base adm] at z
  erw [mem_support_bind_iff] at z
  obtain ⟨sk,hsk,hz⟩ := z
  erw [mem_support_bind_iff] at hz
  obtain ⟨v,hv,hz⟩ := hz
  erw [support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨rfl,he⟩ := Prod.mk.inj hz
  obtain ⟨rfl,cachelog⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj cachelog
  exact ⟨hsk,rfl,rfl,v,hv,rfl,rfl,rfl,
    PS.sign_correct e S.C.base k (S.C.encode ∘ M) ((v : BLSScalar) • base.val) (smul_ne_zero v.ne_zero base.property)⟩

end HolderPorts
end DeviceBinding.PSFour
