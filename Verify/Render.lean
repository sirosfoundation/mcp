-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Interface

/-! Interleave an optional verification between whole holder actions.
The direct-read allowance and the verification reserve stay separate.
Only the issuer's interpretation evaluates the keyed transition. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Instruction (P : Port) (Q : Type) (n : ℕ) (S : Type) where
  | ordinary (a : P.Step n S)
  | ask (pick : S → ProbComp (Option Q × S)) (hear : S → Option Bool → S)

namespace Instruction
variable {P : Port} {Q S : Type} {n : ℕ}
    (verifyCall : Q → StateT P.Table ProbComp Bool)

def restrictRead (c : Port.Caps) (v : ℕ) (a : P.Ask n) (hear : P.Answer → S) :
    P.Ask n × (P.Answer → S) :=
  match a with
  | .lookup _ => if c.reads ≤ 4*v then (.skip,fun _ => hear .unavailable) else (a,hear)
  | _ => (a,hear)

def debit (c : Port.Caps) : Port.Caps := {c with reads := c.reads - 4}

def admitCheck (c : Port.Caps) (v : ℕ) (req : Option Q) :=
  if 0 < v ∧ 4 ≤ c.reads then req else none

noncomputable def render : List (Instruction P Q n S) → ℕ → P.Continue n S
  | [], _, z => .done z.out
  | .ordinary a :: l, v, z =>
    .toss (a.choose z.mem) fun u =>
      let y := restrictRead z.cap v u.1 (a.hear u.2)
      Port.act z y.2 (render l v) y.1
  | .ask pick hear :: l, v, z =>
    .toss (pick z.mem) fun u =>
      match admitCheck z.cap v u.1 with
      | none => render l v {z with mem := hear u.2 none}
      | some q =>
        .toss ((verifyCall q).run z.table) fun r =>
          render l (v-1) {z with mem := hear u.2 (some r.1),table := r.2,cap := debit z.cap}

theorem checked (l : List (Instruction P Q n S)) (v : ℕ) :
    Port.Checked (render verifyCall l v) := by
  induction l generalizing v with
  | nil => exact fun _ => ⟨trivial,trivial⟩
  | cons a l ih =>
    intro z
    cases a with
    | ordinary a =>
      simp only [render,Tree.permits,Tree.budget]
      exact ⟨fun _ => (Port.checkedAct z _ _ (ih v) _).1,fun _ => (Port.checkedAct z _ _ (ih v) _).2⟩
    | ask pick hear =>
      rw [render,Tree.permits,Tree.budget,← forall_and]
      intro u
      split
      · exact ih v _
      · rw [Tree.permits,Tree.budget,← forall_and]
        intro r
        exact ih (v-1) _

variable (W : Port.World P)
def Grows := ∀ q t b, W.small t b → ∀ r ∈ support ((verifyCall q).run t), W.small r.2 (b+4)

theorem capacity (good : Grows verifyCall W) (limit : ℕ) (l : List (Instruction P Q n S)) (v : ℕ) :
    W.room limit (render verifyCall l v) := by
  induction l generalizing v with
  | nil =>
    intro z b sz h
    rw [render,Tree.safe]
    exact W.mono _ _ _ sz (by omega)
  | cons a l ih =>
    intro z b sz h
    cases a with
    | ordinary a =>
      rw [render,Tree.safe]
      exact fun _ _ => W.roomAct limit _ (ih v) z b sz h _ _
    | ask pick hear =>
      rw [render,Tree.safe]
      intro u _
      split
      · exact ih v _ b sz h
      · rename_i q e
        have left : 4 ≤ z.cap.reads := by
          unfold admitCheck at e
          split at e
          · exact (by assumption : 0 < v ∧ 4 ≤ z.cap.reads).2
          · contradiction
        rw [Tree.safe]
        intro r hr
        have align : b + z.cap.reads = (b+4) + (debit z.cap).reads := by
          simp only [debit]; omega
        rw [align]
        exact ih (v-1) _ (b+4) (good q _ b sz r hr) (by dsimp only; rw [←align]; exact h)

end Instruction

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
