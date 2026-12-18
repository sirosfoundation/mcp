-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecNativeDate
import DeviceBinding.SharpVecComplete

namespace DeviceBinding.SharpVec.Reuse
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
open Socket.Credential.BbsSharp (honestHolder)
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (r : Draw p) (H : Address L N D → FieldWord)
local notation "F" => prepared p n hash w r
local notation "Q" => queries p n hash cyclic w r
local notation "T" => wallet p n hash cyclic w r H

/-- Plug the vector implementation into the original DATE driver.
This describes the presentation step after the wallet's guard. -/
def driver : SharpDate.Driver (Packet L N D) :=
  ⟨⟨localDate p.date,p.bases.pg,(F).dateView,cyclic,opening p w r,r.tape⟩,
    fun _ date => ⟨(F).points,(F).disclosed,
      honestHolder (w.holder + r.t.shift) r.t.holderMask (scalarAnswer (H (Q 0))),
      honestProof (secrets w r.t r.rho) r.t.mask (scalarAnswer (H (Q 1))),date⟩⟩

local notation "S" => driver p n hash cyclic w r H
local notation "Z" => SharpDate.Driver.call S

theorem driver_run : (S).run (H ∘ Address.date) = T := rfl

theorem projected :
    (Z).opening.1 = w.value (p.layout.pos p.date.position) ∧
    (Z).opening.2 = r.rho p.date.position ∧
    (Z).statement.commitment = (T).points.commitments p.date.position ∧
    (Z).statement.digest = hash p n (T).disclosed (T).points.commitments ∧
    (Z).statement.nonce = n ∧
    Q 2 = Address.date (Z).key ∧
    (Z).prove (H ∘ Address.date) = (T).date :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_reader (H' : Address L N D → FieldWord) (s : Siblings L N)
    (actual : s.date = (wallet p n hash cyclic w r H').date) :
    plugin p n hash T s 0 =
      SharpDate.ReaderReuse.readCall Z (H ∘ Address.date) (H' ∘ Address.date) := by
  unfold plugin
  rw [actual]
  rfl

section Cores
variable {M U J W : ℕ} {Msg Raw GT : Type}
    {b : BbsDate.Config M 1 Msg} (a : b.Prepared U) (B : BbsDate.Addresses → FieldWord)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (c : PSDate.Config W 1 J Raw) (u : PSDate.Holder W Raw)
    (nonce : PluginNonce) (dig : BindingDigest) (v : c.Tape)
    (cyc : Function.Bijective (fun z : BLSScalar => z • c.pg.Y1))
    (P : PSDate.Address GT W 1 J → FieldWord)

local notation "BC" => SharpDate.Driver.call (SharpDate.bbsDriver a B)
local notation "PC" => SharpDate.Driver.call (SharpDate.psDriver e c u nonce dig v cyc P)
local notation "Y" => c.wallet u nonce dig v e cyc P
local notation "View" => SharpDate.observe (localDate p.date) p.bases.pg
  (Front.dateView (front p n hash (Packet.points T) (Packet.disclosed T))) (Packet.date T)

theorem swap_ps (inputs : PC = Z) (reply : P (.inr (PC).key) = H (.date (Z).key)) :
    SharpDate.observe c.date c.pg (c.dateView (Y).1) (Y).1.dateProof = View :=
  SharpDate.Call.view_eq PC Z inputs (P ∘ Sum.inr) (H ∘ Address.date) reply

theorem swap_bbs (inputs : BC = Z) (reply : B (1,(BC).key) = H (.date (Z).key))
    (o : BbsDate.Decorated (BbsDate.Packet M 1 Msg)) (present : a.wallet B = some o) :
    SharpDate.observe b.date b.pg (b.dateView o.1) o.1.dateProof = View := by
  have E := SharpDate.bbs_call a B o present
  rw [E.1,E.2.1]
  exact SharpDate.Call.view_eq BC Z inputs (fun k => B (1,k)) (H ∘ Address.date) reply

end Cores

end DeviceBinding.SharpVec.Reuse
