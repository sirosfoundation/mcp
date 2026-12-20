-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiBudget

/-! The table reflects every prior read and every attempted live show.
The deterministic allowance charges all the remaining direct reads before
the remaining shows. The tighter bound in Tree.charge uses the real path. -/
namespace Socket.Credential.MultiUser.Port
open OracleComp OracleSpec ENNReal Session
variable {P : Port} {n : ℕ} {S : Type}

structure World (P : Port) where
  sign : P.Message → ProbComp (Option P.Signature)
  present : P.Message → Option P.Signature → P.Nonce × P.Table → ProbComp (P.Delivery × P.Table)
  mock : P.Message → P.Nonce × P.Table → ProbComp (P.Delivery × P.Table)
  price : P.Message → P.Nonce × P.Table → ℝ≥0∞
  small : P.Table → ℕ → Prop
  rate : ℝ≥0∞
  width : ℕ
  mono : ∀ t a b, small t a → a ≤ b → small t b
  read : ∀ h t b, small t b → ∀ r ∈ support (P.read h t), small r.2 (b+1)
  cell : ∀ m, P.admit m ∧ P.ready m → ∀ i t b, small t b →
    price m (i,t) ≤ (b : ℝ≥0∞) * rate
  wallet : ∀ m, P.admit m ∧ P.ready m → ∀ i t b, small t b →
    ∀ x ∈ support (sign m), x ≠ none →
      tv (mock m (i,t)) (present m x (i,t)) ≤ price m (i,t) ∧
        ∀ y ∈ support (present m x (i,t)), small y.2 (b+width)

namespace World
variable (W : World P)

noncomputable def allowance (b : ℕ) : ℕ → ℝ≥0∞
  | 0 => 0
  | r+1 => (b : ℝ≥0∞) * W.rate + allowance (b+W.width) r

def room (limit : ℕ) (k : P.Continue n S) : Prop :=
  ∀ (z : P.State n S) b, W.small z.table b →
    b + z.cap.reads + W.width * z.cap.shows ≤ limit →
      Tree.safe W.sign W.present W.mock W.price (fun y : P.End S => W.small y.2.1 limit)
        (k z) (W.allowance (b+z.cap.reads) z.cap.shows)

theorem allowance_mono {b c r s : ℕ} (h : b ≤ c) (k : r ≤ s) :
    W.allowance b r ≤ W.allowance c s := by
  induction r generalizing b c s with
  | zero => rw [allowance]; exact zero_le
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [allowance,allowance]
      exact add_le_add (by gcongr)
        (ih (by omega) (by omega))

end World
end Socket.Credential.MultiUser.Port
