-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Mixed
import Socket.Proofs.UnforgeT.Win

/-! # The existing BBS mixed-layout socket as a credential core

This adapter uses the existing pair and tree soundness hypotheses. -/

namespace Socket.Credential.BbsMixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : LayoutSocket F G L P S I)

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

def adapter : Mixed (P := P) (scheme X) G Msg S where
  frame := {
    pg := X.pg
    enc := enc
    admits := admitRaw
    pkOf := fun o => X.pkOf (S.stmt X.core o)
    context := fun o => X.dom (S.stmt X.core o)
    commitments := fun o => X.coreC (S.stmt X.core o)
    indices := fun o => X.cidx (S.stmt X.core o)
    disclosed := disclosed
    Statement := fun p => (X.plug p).StmtT S
    statement := fun p => (X.plug p).stmtAt S
    meaning := X.meaning
    wire := X.wire }
  layout := X.layout
  core o π := fromCore X (X.coreRes o π)
  plugin p o π := X.plugRes p o π

local notation "Y" => adapter X enc admitRaw disclosed

/-- The existing BBS hypotheses supply the whole abstract mixed-layout contract. -/
theorem sound (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOKT X enc disclosed) (hdom : DomOKT X)
    (hiss : IssLinkT X enc admitRaw) : (Y).Sound := by
  refine ⟨hdom, hwired, ?_, ?_, fun M a o _ p => hiss M o p a⟩
  · intro k o π ok key pair
    have hc := hcore k (S.stmt X.core o) (S.proof X.core o) π key pair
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
    exact LayoutProof.sound_holds S X.pg (X.plug p) (X.meaning p) (X.ext p) o π (hplug p) pair

theorem satisfies_iff (o : Out) (M : Fin L → Msg) :
    (Y).frame.Satisfies M o ↔ SatT X enc disclosed M o := Iff.rfl

end Socket.Credential.BbsMixed
