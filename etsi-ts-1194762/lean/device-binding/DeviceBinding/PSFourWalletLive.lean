-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourWalletInputs
import DeviceBinding.PSFourHolderTrace
import DeviceBinding.PSDatePmOriginal

/-! # Acceptance from the actual fresh PS signing prefix

No credential signature is given in advance. The device is still a local
premise here. The exact raw record, key and later nonce are checked in
the original packet predicate. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : PSDate.Holder L Msg) (nonce : PluginNonce)
    (t : S.C.Tape) (cyclic : Function.Bijective (fun r : BLSScalar => r • S.C.pg.Y1))
    (msg : S.codec.Stmt) (first : S.codec.First)
    (resp : DeviceResponses limbs cfg.reps)
local notation "A" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "decodedMsg" => DeviceCanonicalCodecs.Stmt.decoded S.codec msg
local notation "framed" => S.digest (DecodedDeviceMessage.env decodedMsg)


open OracleComp OracleSpec
variable [AddCommGroup Tom] [Module TomScalar Tom]
  [DecidableEq (PSFour.Address GT L N D)]
  (a : Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
  (base : {b : BlsG1 // b ≠ 0}) (M : Fin L → Msg)
  (after : PSDate.Holder L Msg → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc))
      S.Packet)

local notation "out" => S.walletPacket w nonce t cyclic msg first resp a
local notation "ask" => S.walletQueries e w nonce t cyclic msg first
local notation "prefixRun" => HolderPorts.issuancePrefix S M after e base

theorem issued_packet (ready : S.C.Ready M) (keep : S.C.keep t.mask = true)
    {sk : PS.Secret BLSScalar L} {σ : Cache (PSFour.Address GT L N D) A}
    {log : List (Fin L → Msg)} (hx : (sk,w,σ,log) ∈ support prefixRun)
    (linked : PS.commitments S.C.pg S.C.pos (S.C.toConfig.fullVector w) t.two.opening =
        (decodedMsg).coreCommitments)
    (read : S.readNonce msg = some nonce.val)
    (device : (S.codec.compactFS (profile := profile) S.order S.messageHash S.C.pg S.G S.H).accepts
      msg ⟨first,resp,a 3⟩ (a 3) = true) :
    log = [M] ∧ σ = (fun _ => none) ∧ w.record = M ∧
    S.AcceptsPacket e Subtype.val (sk,log,nonce,out,a) ∧
    ∀ i, S.keys e out i = ask i := by
  obtain ⟨_,hl,hσ,v,_,hw,hm,hk,_⟩ := HolderPorts.supportedStart S M after e base ready.admits hx
  have hwallet : S.C.Valid e w := hw.symm ▸ S.C.issuedValid e base M ready sk v
  obtain ⟨coh,_,firstThree,last⟩ := (S.accepts e (out,a) a).mp
    (S.wallet_checks e w nonce t cyclic msg first resp a hwallet keep linked read device)
  refine ⟨hl,hσ,hm,⟨coh,?_,rfl,firstThree,last⟩,
    S.wallet_reads e w nonce t cyclic msg first resp a hwallet⟩
  exact hk

end DeviceBinding.PSFour.Setup
