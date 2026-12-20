-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiWorld
import Socket.Credential.MultiMonotone

/-! No caller-supplied capacity assumption for the compiled service. -/
namespace Socket.Credential.MultiUser.Port.World
open OracleComp OracleSpec ENNReal
variable {P : Port} {n : ℕ} {S : Type} (W : World P)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem roomAct (limit : ℕ) (k : P.Continue n S) (ih : W.room limit k)
    (z : P.State n S) (b : ℕ) (sz : W.small z.table b)
    (h : b + z.cap.reads + W.width * z.cap.shows ≤ limit)
    (hear : P.Answer → S) (req : P.Ask n) :
    Tree.safe W.sign W.present W.mock W.price (fun y : P.End S => W.small y.2.1 limit)
      (act z hear k req) (W.allowance (b+z.cap.reads) z.cap.shows) := by
  classical
  cases req with
  | skip => exact ih _ b sz h
  | issue m =>
    rw [act]
    split
    · exact ih _ b sz h
    · dsimp only
      split
      · rw [Tree.safe]; exact fun _ _ => ih _ b sz h
      · exact ih _ b sz h
  | reserve i m =>
    rw [act]
    split
    · dsimp only
      split
      · rw [Tree.safe]; exact ⟨ih _ b sz h,ih _ b sz h⟩
      · exact ih _ b sz h
    · exact ih _ b sz h
  | lookup a =>
    rw [act]
    split
    · exact ih _ b sz h
    · rename_i pos
      rw [Tree.safe]
      intro r hr
      have e : b+z.cap.reads = b+1+(z.cap.reads-1) := by omega
      rw [e]
      refine ih _ (b+1) (W.read a _ _ sz r hr) ?_
      dsimp only
      omega
  | display i q =>
    rw [act]
    dsimp only
    split
    · exact ih _ b sz h
    · rename_i pos
      have dropped (s : S) :
          Tree.safe W.sign W.present W.mock W.price
            (fun y : P.End S => W.small y.2.1 limit)
            (k {z with
              mem := s, trail := (q,z.table,none)::z.trail,
              cap := {z.cap with shows := z.cap.shows-1}})
            (W.allowance (b+z.cap.reads) z.cap.shows) := by
        refine Tree.more _ _ _ _ _ _ (ih _ b sz ?_) (W.allowance_mono le_rfl (Nat.sub_le _ _))
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) h
      split
      · exact dropped _
      · rename_i m _
        split
        · rename_i ok
          rw [Tree.safe]
          have e : z.cap.shows = (z.cap.shows-1)+1 := by omega
          refine ⟨W.allowance (b+W.width+z.cap.reads) (z.cap.shows-1),?_,?_⟩
          · conv => rhs; rw [e,allowance]
            rw [show b + W.width + z.cap.reads = b + z.cap.reads + W.width by omega]
            exact add_le_add ((W.cell m ok q _ b sz).trans
              (by apply mul_le_mul_left; exact_mod_cast Nat.le_add_right b z.cap.reads)) le_rfl
          · intro r hr live
            obtain ⟨v,grow⟩ := W.wallet m ok q _ b sz r hr live
            refine ⟨v,fun y hy => ih _ (b+W.width) (grow y hy) ?_⟩
            dsimp only
            have step := congrArg (W.width * ·) e
            rw [Nat.mul_succ] at step
            omega
        · exact dropped _
  | corrupt i =>
    rw [act]
    dsimp only
    split
    · split <;> exact ih _ b sz h
    · split
      · rw [Tree.safe]; exact fun _ _ => ih _ b sz h
      · exact ih _ b sz h

theorem capacity (limit : ℕ) (xs : List (P.Step n S)) : W.room limit (compile xs) := by
  induction xs with
  | nil =>
    intro z b sz h
    rw [compile,Tree.safe]
    exact W.mono _ _ _ sz (by omega)
  | cons x xs ih =>
    intro z b sz h
    rw [compile,Tree.safe]
    exact fun u _ => W.roomAct limit _ ih z b sz h (x.hear u.2) u.1

end Socket.Credential.MultiUser.Port.World
