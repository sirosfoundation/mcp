-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiResult
import Socket.Credential.MultiPilotProjection

/-! Literal policies of the compiled controller. These equations hold
for all continuations and arbitrary prior histories, even at zero budget. -/
namespace Socket.Credential.MultiUser.Port
variable {P : Port} {n : ℕ} {S : Type} (z : P.State n S)
    (hear : P.Answer → S) (k : P.Continue n S) (i : Fin n)

def released (r : P.Signature) : P.State n S :=
  {z with
    mem := hear (.secret r)
    cap := {z.cap with corruptions := z.cap.corruptions - 1}
    openSlots := Function.update z.openSlots i none
    closed := Function.update z.closed i (some (some r))}

theorem first (m : P.Message) (active : z.openSlots i = some m)
    (ok : P.admit m ∧ P.ready m) (left : 0 < z.cap.corruptions) :
    act z hear k (.corrupt i) =
      .reveal i m active z.out (fun r => k (released z hear i r)) := by
  classical
  rw [act]
  dsimp only
  split
  · rename_i h; simp [active] at h
  · rename_i x h
    have ex : x = m := Option.some.inj (h.symm.trans active)
    subst x
    rw [ite_eq_left (And.intro left ok)]
    rfl

theorem repeated (r : P.Signature) (later : P.Answer → S) :
    act (released z hear i r) later k (.corrupt i) =
      k {released z hear i r with mem := later (.secret r)} := by
  classical
  rw [act]
  dsimp only
  split
  · simp [released]
  · rename_i h; simp [released] at h

theorem closedShow (r : P.Signature) (later : P.Answer → S) (q : P.Nonce) :
    let w := released z hear i r
    act w later k (.display i q) =
      k {w with
         mem := later .unavailable
         trail := (q,w.table,none) :: w.trail
         cap := {w.cap with shows := w.cap.shows - 1}} := by
  classical
  dsimp only
  rw [act]
  dsimp only
  split
  · rename_i h; simp [released] at h; simp [released]; rw [h]
  · split
    · rfl
    · rename_i h; simp [released] at h

theorem failed (off : z.openSlots i = none) (denied : z.closed i = some none) :
    act z hear k (.corrupt i) = k {z with mem := hear .unavailable} ∧
    ∀ m, act z hear k (.reserve i m) = k {z with mem := hear .unavailable} := by
  classical
  constructor
  · rw [act]
    dsimp only
    split
    · rw [denied]
    · rename_i h; simp [off] at h
  · intro m
    simp [act,denied]

theorem duplicate (r : P.Signature) (later : P.Answer → S) (m : P.Message) :
    act (released z hear i r) later k (.reserve i m) =
      k {released z hear i r with mem := later .unavailable} := by
  classical
  simp [act,released]

end Socket.Credential.MultiUser.Port
