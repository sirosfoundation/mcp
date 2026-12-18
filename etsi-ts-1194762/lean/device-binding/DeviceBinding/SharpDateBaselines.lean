-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateCall
import DeviceBinding.PSDateWallet
import DeviceBinding.BbsDateHonest

/-! Exact calls to the existing DATE prover in both reference wallets.
BBS may refuse. Its returned proof is compared only on a successful call. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N U D : ℕ} {Msg GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    {b : BbsDate.Config L N Msg} (a : b.Prepared U)
    (c : PSDate.Config L N D Msg) (u : PSDate.Holder L Msg)
    (n : PluginNonce) (dig : BindingDigest) (v : c.Tape)
    (cyc : Function.Bijective (fun r : BLSScalar => r • c.pg.Y1))

theorem bbs_call (oracle : BbsDate.Addresses → FieldWord) (o : BbsDate.Decorated (BbsDate.Packet L N Msg))
    (h : a.wallet oracle = some o) :
    b.dateView o.1 = b.dateView a.packet ∧
    o.1.dateProof = presentDate b.date b.pg (b.dateView a.packet) a.cyclic a.opening a.tape
      (fun payload => oracle (1,payload)) ∧
    a.queries 1 = (1,dateKey b.date b.pg (b.dateView a.packet) a.cyclic a.opening a.tape) := by
  simp only [BbsDate.Config.Prepared.wallet] at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

theorem ps_call (oracle : PSDate.Address GT L N D → FieldWord) :
    let o := c.wallet u n dig v e cyc oracle
    c.dateView o.1 = c.dateStatement u n dig v ∧
    o.1.dateProof = presentDate c.date c.pg (c.dateStatement u n dig v) cyc
      (c.openingAtDate u v) v.date (fun payload => oracle (.inr payload)) ∧
    c.queries u n dig v e cyc 1 =
      .inr (dateKey c.date c.pg (c.dateStatement u n dig v) cyc (c.openingAtDate u v) v.date) :=
  ⟨rfl,rfl,rfl⟩

end DeviceBinding.SharpDate
