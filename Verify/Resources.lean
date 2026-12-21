-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Render

/-! Specialize the checked history, exposure and deferred-disclosure
comparisons to the new instruction stream. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Instruction
variable {P : Port} {Q S B : Type} {n : ℕ} (check : Q → StateT P.Table ProbComp Bool)
    (W : Port.World P) (l : List (Instruction P Q n S)) (v : ℕ)
    (s : S) (t : P.Table) (c : Port.Caps)
local notation "z" => Port.start P n s t c
local notation "path" => render check l v z

theorem resources (grow : Grows check W) (small : W.small t 0) :
    Tree.charge W.sign W.present W.price path (fun _ => none) ≤
      (((c.shows * c.reads + W.width * c.shows.choose 2 : ℕ) : ℝ≥0∞) * W.rate) ∧
    ∀ y ∈ support (Tree.play W.sign W.present Tree.snapshot path (fun _ => none) []),
      W.small y.1.2.1 (c.reads + W.width * c.shows) ∧ Proven W.sign y.2 := by
  let limit := c.reads + W.width * c.shows
  have fit : 0 + (z).cap.reads + W.width * (z).cap.shows ≤ limit := by
    change 0 + c.reads + W.width * c.shows ≤ limit
    simp [limit]
  have ok := capacity check W grow limit l v z 0 small fit
  have e := Tree.limits W.sign W.present W.mock W.price _ _ (fun _ => none) [] _
    ok (Tree.initial W.sign)
  rw [W.allowance_eq,Nat.zero_add] at e
  refine ⟨e.1,fun y hy => ⟨e.2 y hy,?_⟩⟩
  exact (Tree.history W.sign W.present P.admit P.ready _ (fun _ => none) []
    (checked check l v z).1 (Tree.initial W.sign) (by simp [entitled]) hy).1

theorem compare (grow : Grows check W) (small : W.small t 0)
    (draw : P.Message → ProbComp P.Signature) (coin : P.Message → ProbComp Bool)
    (δ : ℝ≥0∞)
    (splitLaw : ∀ m, P.admit m ∧ P.ready m → W.sign m =ᵈ Tree.mixture draw coin m)
    (refusal : ∀ m, P.admit m ∧ P.ready m → Pr{let b ← coin m}[b = false] ≤ δ)
    (f : P.End S → List P.Message → ProbComp B) :
    Session.tv (Tree.delayed W.sign coin W.mock f path [])
      (Tree.play W.sign W.present Tree.snapshot path (fun _ => none) [] >>= fun y => f y.1 (entitled y.2)) ≤
      (c.corruptions : ℝ≥0∞) * δ +
      Tree.charge W.sign W.present W.price path (fun _ => none) := by
  let limit := 0 + c.reads + W.width * c.shows
  have h := checked check l v z
  have ok := capacity check W grow limit l v z 0 small le_rfl
  rw [Tree.play_bind]
  simp only [Tree.snapshot,pure_bind]
  exact Tree.comparison W.sign draw coin W.present W.mock W.price _ _ δ
    splitLaw (fun m hm => (refusalPrice _ _ _ _ (splitLaw m hm)).trans (refusal m hm))
    _ c.issues c.corruptions h.1 h.2 _ _ ok f

end Instruction

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
