-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiCapacity
import Socket.Credential.MultiComparison
import Socket.Credential.MultiClientLaw

/-! Composition for the actual mixed service. In particular phase one
is not a parameter supplying a desired comparison or a privileged ledger.
The compiler handles all the observer's choices and transitions. -/
namespace Socket.Credential.MultiUser.Port
open OracleComp OracleSpec ENNReal Session
variable {P : Port} {n : ℕ} {S B : Type}

structure Game (P : Port) (n : ℕ) (S : Type) where
  steps : List (P.Step n S)
  first : S
  table : P.Table
  cap : Caps

namespace World
variable (W : World P) (G : P.Game n S)

noncomputable def play :=
  Tree.play W.sign W.present Tree.snapshot
    (compile G.steps (start P n G.first G.table G.cap)) (fun _ => none) []

noncomputable def exposure :=
  Tree.charge W.sign W.present W.price
    (compile G.steps (start P n G.first G.table G.cap)) (fun _ => none)

def peak (t : ℕ) := t + G.cap.reads + W.width * G.cap.shows

theorem allowance_eq (b k : ℕ) :
    W.allowance b k =
      (((k * b + W.width * k.choose 2 : ℕ) : ℝ≥0∞) * W.rate) := by
  induction k generalizing b with
  | zero => simp [allowance]
  | succ k ih =>
    rw [allowance,ih,← add_mul,← Nat.cast_add]
    congr 2
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    ring

theorem valid (t : ℕ) (small : W.small G.table t) :
    Tree.safe W.sign W.present W.mock W.price (fun y : P.End S => W.small y.2.1 (W.peak G t))
      (compile G.steps (start P n G.first G.table G.cap))
      (W.allowance (t+G.cap.reads) G.cap.shows) :=
  W.capacity _ G.steps _ t small le_rfl

theorem resources (t : ℕ) (small : W.small G.table t) :
    W.exposure G ≤
      (((G.cap.shows * (t + G.cap.reads) + W.width * G.cap.shows.choose 2 : ℕ) : ℝ≥0∞) * W.rate) ∧
    ∀ z ∈ support (W.play G), W.small z.1.2.1 (W.peak G t) ∧ Proven W.sign z.2 ∧
      ∀ m ∈ entitled z.2, P.admit m ∧ ∃ r, some r ∈ support (W.sign m) := by
  have E := Tree.limits W.sign W.present W.mock W.price _ _ (fun _ => none) [] _
    (W.valid G t small) (Tree.initial W.sign)
  rw [W.allowance_eq] at E
  refine ⟨E.1,fun z hz => ?_⟩
  have H := Tree.history W.sign W.present P.admit P.ready _ (fun _ => none) []
    (checked G.steps (start P n G.first G.table G.cap)).1 (Tree.initial W.sign) (by simp [entitled]) hz
  exact ⟨E.2 z hz,H.1,fun m hm => ⟨H.2 m hm,H.1.issued W.sign m hm⟩⟩

theorem transfer (t : ℕ) (small : W.small G.table t)
    (draw : P.Message → ProbComp P.Signature) (grant : P.Message → ProbComp Bool)
    (δ : ℝ≥0∞)
    (splitLaw : ∀ m, P.admit m ∧ P.ready m → W.sign m =ᵈ Tree.mixture draw grant m)
    (refusal : ∀ m, P.admit m ∧ P.ready m → tv (W.sign m) (some <$> draw m) ≤ δ)
    (f : P.End S → List P.Message → ProbComp B) :
    tv (Tree.delayed W.sign grant W.mock f
          (compile G.steps (start P n G.first G.table G.cap)) [])
      (W.play G >>= fun z => f z.1 (entitled z.2)) ≤
        (G.cap.corruptions : ℝ≥0∞) * δ + W.exposure G := by
  have h := checked G.steps (start P n G.first G.table G.cap)
  rw [play,Tree.play_bind]
  simp only [Tree.snapshot,pure_bind]
  exact Tree.comparison W.sign draw grant W.present W.mock W.price _ _ δ
    splitLaw refusal _ G.cap.issues G.cap.corruptions h.1 h.2 _ _ (W.valid G t small) f

end World
end Socket.Credential.MultiUser.Port
