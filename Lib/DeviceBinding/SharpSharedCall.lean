-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecDriver
import DeviceBinding.DateSelectedSix

/-! Inspect the actual BBS draw on success, and the two other
wallet constructors at their respective replies. No table is reset
or coupled across credentials. Only the local range call is compared. -/

namespace DeviceBinding.DateComparison.Native
open AcceptedTranscript AcceptedTranscript.G2 Star Socket SharpVec.Reuse
open OracleComp OracleSpec BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

def projection (a : SharpDate.Call) (reply : FieldWord) :=
  a.view (fun _ => reply)

theorem readback (a : SharpDate.Call) (reply : FieldWord) :
    (projection a reply).payload = a.key :=
  SharpDate.date_readback _ _ _ _ _ _ reply

section Bbs
open BbsDate.Config.Single
variable {L N U : ℕ} {Msg : Type} {b : BbsDate.Config L N Msg}
    (s : b.Single U) (w : Witness BLSScalar BlsG1 U N)
    (t : SharpDate.Tape b.date)

def bbsCall : SharpDate.Call :=
  ⟨localDate b.date,b.pg,s.ds,s.cyclic,s.op w,t⟩

def bbsView (b : BbsDate.Config L N Msg) (o : BbsDate.Packet L N Msg) :=
  SharpDate.observe (localDate b.date) b.pg (b.dateView o) o.dateProof

theorem bbs_return (σ : Table) (u : AttemptTape BLSScalar U N)
    (o : BbsDate.Decorated (BbsDate.Packet L N Msg)) (τ : Table)
    (ok : (some o,τ) ∈ support (s.play w σ u t)) :
    s.dateAddress w t = (1,(bbsCall s w t).key) ∧
    bbsView b o.1 = projection (bbsCall s w t) (o.2 1) := by
  classical
  unfold play at ok
  split at ok
  · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ok
    obtain ⟨_,_,_,_,ok⟩ := ok
    have present := congrArg Prod.fst ok
    dsimp only at present
    split at present
    · cases present
      exact ⟨rfl,rfl⟩
    · contradiction
  · simp at ok

end Bbs

section Ps
variable {L N D : ℕ} {Msg GT : Type} (c : PSDate.Config L N D Msg)
    (u : PSDate.Holder L Msg) (n : PluginNonce) (d : BindingDigest)
    (t : c.Tape) (cyclic : Function.Bijective (fun z : BLSScalar => z • c.pg.Y1))
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def psCall : SharpDate.Call :=
  ⟨localDate c.date,c.pg,c.dateStatement u n d t,cyclic,c.openingAtDate u t,t.date⟩

def psView (c : PSDate.Config L N D Msg) (o : PSDate.Packet L N D Msg) :=
  SharpDate.observe (localDate c.date) c.pg (c.dateView o) o.dateProof

theorem ps_return (P : PSDate.Address GT L N D → FieldWord) :
    let a := psCall c u n d t cyclic
    c.queries u n d t e cyclic 1 = .inr a.key ∧
    psView c (c.wallet u n d t e cyclic P).1 = projection a (P (.inr a.key)) :=
  ⟨rfl,rfl⟩
end Ps

section Keyed
open SharpVec SharpVec.Honest
open Socket.Credential.SharpVec
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyc : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (r : Draw p)

def sharpCall : SharpDate.Call :=
  ⟨localDate p.date,p.bases.pg,(prepared p n hash w r).dateView,cyc,opening p w r,r.tape⟩

def sharpView (o : Packet L N D) :=
  SharpDate.observe (localDate p.date) p.bases.pg
    (front p n hash o.points o.disclosed).dateView o.date

theorem sharp_return (H : Address L N D → FieldWord) :
    let a := sharpCall p n hash cyc w r
    queries p n hash cyc w r 2 = .date a.key ∧
    sharpView p n hash (wallet p n hash cyc w r H) = projection a (H (.date a.key)) :=
  ⟨rfl,rfl⟩
end Keyed

end DeviceBinding.DateComparison.Native
