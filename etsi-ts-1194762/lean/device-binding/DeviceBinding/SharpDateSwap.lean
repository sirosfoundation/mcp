-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateDriver

/-! Compare the actual DATE projection, including the recomputed address
and verification function. Equal inputs concern the range call only.
In particular no equality of credentials, packet formats, core challenges,
or outputs of the DATE prover is a hypothesis. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Projection where
  statement : DateRangePortStatement
  proof : DateProof
  payload : ByteArray
  check : FieldWord → Bool

def observe (d : Request) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (y : DateProof) : Projection :=
  ⟨s,y,readKey d pg s y,fun word => (d.fs pg).accepts s y (bbsScalarView word)⟩

def Call.view (a : Call) (H : ByteArray → FieldWord) :=
  observe a.d a.pg a.statement (a.prove H)

theorem Call.view_eq (a b : Call) (h : a = b) (H K : ByteArray → FieldWord)
    (old : H a.key = K b.key) : a.view H = b.view K := by
  subst b
  unfold Call.view Call.prove presentDate
  unfold Call.key at old
  rw [old]

variable {L U M D : ℕ} {Msg Raw GT : Type}
  {b : BbsDate.Config L 1 Msg} (a : b.Prepared U) (B : BbsDate.Addresses → FieldWord)
  [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (c : PSDate.Config M 1 D Raw) (u : PSDate.Holder M Raw)
  (n : PluginNonce) (dig : BindingDigest) (v : c.Tape)
  (cyc : Function.Bijective (fun r : BLSScalar => r • c.pg.Y1))
  (P : PSDate.Address GT M 1 D → FieldWord)
  (p : Parameters) (d : Request) (hash : Digest) (H : Address → FieldWord)
  (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
  (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)

local notation "BC" => Driver.call (bbsDriver a B)
local notation "PC" => Driver.call (psDriver e c u n dig v cyc P)
local notation "SC" => Driver.call (sharpDriver p d n hash H cyclic w t rho tape)
local notation "Y" => c.wallet u n dig v e cyc P
local notation "Z" => wallet p d n hash H cyclic w t rho tape
local notation "W" => observe d p.pg (Front.dateView (front p d n hash (Packet.points Z))) (Packet.date Z)

theorem swap_ps (inputs : PC = SC)
    (reply : P (.inr (PC).key) = H (.date (SC).key)) :
    observe c.date c.pg (c.dateView (Y).1) (Y).1.dateProof = W :=
  Call.view_eq PC SC inputs (P ∘ Sum.inr) (H ∘ Address.date) reply

theorem swap_bbs (inputs : BC = SC)
    (reply : B (1,(BC).key) = H (.date (SC).key))
    (o : BbsDate.Decorated (BbsDate.Packet L 1 Msg)) (present : a.wallet B = some o) :
    observe b.date b.pg (b.dateView o.1) o.1.dateProof = W := by
  have E := bbs_call a B o present
  rw [E.1,E.2.1]
  exact Call.view_eq BC SC inputs (fun k => B (1,k)) (H ∘ Address.date) reply

end DeviceBinding.SharpDate
