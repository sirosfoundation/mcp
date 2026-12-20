-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Pair
import Socket.Proofs.Unforge.Cases

/-! # The existing BBS pair socket as a credential core

This is the only layer that interprets the two BBS core alternatives
and embeds conflicting openings into the BBS generator list. -/

namespace Socket.Credential.Bbs
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

def scheme : Scheme F L where
  Key := I.K
  Public := I.PK
  Domain := F
  Auth := G × F
  Failure := F ⊕ (Fin L → F)
  pk := I.pk
  domain := I.dom
  verifies k d m a := SigEq X.sg d (I.sk k) m a.1 a.2
  failed k d := fun
    | .inl e => I.sk k + e = 0
    | .inr m => Bm X.sg d m = 0

def fromCore : CoreResult F G L → (scheme X).Result
  | .sig ops m A e => .inl ⟨ops,m,(A,e)⟩
  | .key e => .inr (.inl e)
  | .genRel m => .inr (.inr m)

variable (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg))

def adapter : Pair (scheme X) G Msg S where
  frame := {
    pg := X.pg
    enc := enc
    admits := admitRaw
    pkOf := fun o => X.pkOf (S.stmt 0 o)
    context := fun o => X.dom (S.stmt 0 o)
    commitments := fun o => X.coreC (S.stmt 0 o)
    indices := fun o => X.cidx (S.stmt 0 o)
    disclosed := disclosed
    Statement := fun p => Stmt p.succ
    statement := fun p => S.stmt p.succ
    meaning := X.meaning
    wire := X.wire }
  slots := X.slot
  core o π := fromCore X (X.coreRes o π)
  plugin p o π := X.ext p (S.stmt p.succ o) (S.proof p.succ o) π

local notation "Y" => adapter X enc admitRaw disclosed

/-- The existing BBS hypotheses supply the whole abstract pair contract. -/
theorem sound (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X)
    (hiss : IssLink X enc admitRaw) : (Y).Sound := by
  refine ⟨hdom, hwired, ?_, ?_, fun M a o _ p => hiss M o p a⟩
  · intro k o π ok key pair
    have hc := hcore k (S.stmt 0 o) (S.proof 0 o) π key pair
    change (Y).frame.CoreHolds k o (fromCore X (X.coreRes o π))
    change coreHolds _ _ _ _ _ _ _ _ (X.coreRes o π) at hc
    cases e : X.coreRes o π with
    | key v => rw [e] at hc; exact hc
    | genRel v => rw [e] at hc; exact hc
    | sig ops m a b =>
      rw [e] at hc
      obtain ⟨opens,values,disc,auth⟩ := (show _ ∧ _ ∧ _ ∧ _ from hc)
      refine ⟨opens, values, ?_, auth⟩
      intro u hu
      exact disc (u.1,enc u.2) (by rw [hdisc o ok]; exact List.mem_map_of_mem hu)
  · intro p o π _ pair
    exact hplug p _ _ _ pair

theorem satisfies_iff (o : Out) (M : Fin L → Msg) :
    (Y).frame.Satisfies M o ↔ Sat X enc disclosed M o := Iff.rfl

theorem failed_key (k : I.K) (d e : F)
    (h : (scheme X).failed k d (.inl e)) : -e = I.sk k :=
  neg_eq_of_add_eq_zero_left h

theorem failed_relation (k : I.K) (d : F) (m : Fin L → F)
    (h : (scheme X).failed k d (.inr m)) :
    IsGenRel (allGens X.sg X.pg) ([1,d] ++ List.ofFn m ++ [0,0]) :=
  isGenRel_bm X.sg X.pg d m h

theorem conflict_relation (o : Out) (v : Vector F L (scheme X).Auth)
    (r : (Y).frame.Results) (a c : F × F) (h : (Y).frame.Conflict o v r a c) :
    IsGenRel (allGens X.sg X.pg)
      ([0,0] ++ List.replicate L 0 ++ [a.1-c.1,a.2-c.2]) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ped⟩ := h
  exact isGenRel_ped X.sg X.pg a c ped

end Socket.Credential.Bbs
