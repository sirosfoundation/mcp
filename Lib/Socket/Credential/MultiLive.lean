-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiSharedPort
import Socket.Credential.MultiMixture

/-! A scheduled service on a single initially empty logical table. The coverage price is computed before each show. -/
namespace Socket.Credential.MultiUser
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


variable {H V M R N O : Type} [DecidableEq H] [SampleableType V]
    {admit ready : M → Prop}
    (sign : M → ProbComp (Option R)) (live : M → Option R → N → Cache H V → ProbComp (Exposure.Result H V O))
    (sim : M → N → Cache H V → ProbComp (Exposure.Result H V O))
    (width : ℕ) (order : ℕ)
    (grow : ∀ m, admit m ∧ ready m → ∀ r ∈ support (sign m), r ≠ none →
      Exposure.Growth (Exposure.serve (live m r)) width)
    (single : ∀ m, admit m ∧ ready m → ∀ r ∈ support (sign m), r ≠ none →
      ∀ i t b, CacheSize t b → Session.tv (live m r i t) (sim m i t) ≤ (b : ℝ≥0∞) / order)

open MeasureTheory in
noncomputable def model : Port.World (shared H V N O R admit ready) where
  sign := sign
  present m r q := Exposure.serve (live m r) (some q.1) q.2
  mock m q := Exposure.serve (sim m) (some q.1) q.2
  price _ q := (occupied q.2 : ℝ≥0∞) / order
  small := CacheSize
  width := width
  rate := (order : ℝ≥0∞)⁻¹
  mono _ _ _ h l := h.mono l
  read := read_bound
  cell _ _ _ _ _ ht := by rw [← div_eq_mul_inv]; gcongr; exact (least ht).2
  wallet m hm i t b ht r hr ne := by
    refine ⟨?_,grow m hm r hr ne (some i) t b ht⟩
    let : MeasurableSpace (Option (Exposure.Output H V O) × Cache H V) := ⊤
    exact (measureETVDist_comm _ _).trans_le (Exposure.liftCall _ _
      (fun a => (a : ℝ≥0∞) / order) (single m hm r hr ne) (some i) t _ (least ht).1)

theorem grant_cost {D : Type} [SampleableType D] (f : D → Option R)
    (q : M → ProbComp Bool) (m : M)
    (law : ((fun d => (f d).isNone) <$> ($ᵗ D)) =ᵈ q m) :
    Pr{let b ← accepted q m}[b = false] = Pr{let d ← ($ᵗ D)}[f d = none] := by
  rw [rejected, ← law.prEvent_eq (fun b => b = true),prEvent_map]
  simp

end Socket.Credential.MultiUser
