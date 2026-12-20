-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet
import DeviceBinding.SharpDateBaselines

/-! A common presentation driver. The selected core supplies one DATE invocation
and a continuation packaging its own proof. Core tags and results can vary.
The controller always uses the same range prover. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Call where
  d : Request
  pg : PedGens BlsG1
  statement : DateRangePortStatement
  cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1)
  opening : BLSScalar × BLSScalar
  tape : Tape d

def Call.key (a : Call) := dateKey a.d a.pg a.statement a.cyclic a.opening a.tape

def Call.prove (a : Call) := presentDate a.d a.pg a.statement a.cyclic a.opening a.tape

structure Driver (α : Type) where
  call : Call
  finish : FieldWord → DateProof → α

def Driver.run {α : Type} (a : Driver α) (H : ByteArray → FieldWord) :=
  let reply := H a.call.key
  a.finish reply (produce a.call.d a.call.pg a.call.statement a.call.cyclic a.call.opening a.call.tape reply)

def answers (core date : FieldWord) : Fin 2 → FieldWord :=
  Fin.cases core (fun _ => date)

theorem split_answers (v : Fin 2 → FieldWord) : answers (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

open Socket.Credential.BbsSharp
section Sharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (H : Address → FieldWord)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)

def sharpDriver : Driver Packet :=
  let v := walletPoints p n w t rho
  let f := front p d n hash v
  let a := H (.holder f (t.holderMask • p.holderBase))
  let b := H (.validity f (representation f.statement t.mask))
  ⟨⟨d,p.pg,f.dateView,cyclic,(w.value,rho),tape⟩,
    fun _ date => ⟨v,honestHolder (w.holder + t.shift) t.holderMask (scalarAnswer a),
      honestProof (secrets w t rho) t.mask (scalarAnswer b),date⟩⟩

theorem sharp_run :
    (sharpDriver p d n hash H cyclic w t rho tape).run (H ∘ Address.date) =
      wallet p d n hash H cyclic w t rho tape := rfl
end Sharp

section Bbs
open BbsVectorPrivacy
variable {L U : ℕ} {Msg : Type} {b : BbsDate.Config L 1 Msg} (a : b.Prepared U)
    (H : BbsDate.Addresses → FieldWord)

open Classical in
noncomputable def bbsDriver : Driver (Option (BbsDate.Decorated (BbsDate.Packet L 1 Msg))) :=
  let core := H (a.queries 0)
  let c := scalarAnswer core
  ⟨⟨b.date,b.pg,b.dateView a.packet,a.cyclic,a.opening,a.tape⟩,
    fun reply date =>
      let words := answers core reply
      if a.Valid words then
        some ({a.packet with
          bbs := responseProof c (respond a.holder a.r c a.mask)
          dateProof := date},words) else none⟩

theorem bbs_run : (bbsDriver a H).run (fun key => H (1,key)) = a.wallet H := by
  classical
  let v := H ∘ a.queries
  change (if a.Valid (answers (v 0) (v 1)) then
    some (a.reply (answers (v 0) (v 1)),answers (v 0) (v 1)) else none) = _
  rw [split_answers]
  rfl
end Bbs

section Ps
open Socket.Credential
variable {L D : ℕ} {Msg GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (c : PSDate.Config L 1 D Msg) (u : PSDate.Holder L Msg)
    (n : PluginNonce) (dig : BindingDigest) (v : c.Tape)
    (cyc : Function.Bijective (fun r : BLSScalar => r • c.pg.Y1))
    (H : PSDate.Address GT L 1 D → FieldWord)

def psDriver : Driver (BbsDate.Decorated (PSDate.Packet L 1 D Msg)) :=
  let coreWord := H (c.queries u n dig v e cyc 0)
  let core := c.coreStatement u n dig v
  ⟨⟨c.date,c.pg,c.dateStatement u n dig v,cyc,c.openingAtDate u v,v.date⟩,
    fun reply date => (⟨u.key,core.commitments,u.record ∘ c.rev,dig,n,
      PS.respond (PS.blind u.signature (v.rerand : BLSScalar) v.offset)
        v.mask (c.fullVector u,v.offset,v.opening) (scalarAnswer coreWord),date⟩,answers coreWord reply)⟩

theorem ps_run : (psDriver e c u n dig v cyc H).run (H ∘ Sum.inr) =
    c.wallet u n dig v e cyc H := by
  let words := H ∘ c.queries u n dig v e cyc
  change c.answer u n dig v cyc (answers (words 0) (words 1)) = _
  rw [split_answers]
  rfl
end Ps

end DeviceBinding.SharpDate
