-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourSequence
import Socket.Proofs.Priv.Stat

/-! # Four cache-passing simulations, with failure visible at every stage -/

namespace DeviceBinding.AcceptedTranscript.G1

open CanonicalFourSlot Socket G2 OracleComp OracleSpec ENNReal MeasureTheory

noncomputable def viewDistance {A : Type} (p q : ProbComp A) : ℝ≥0∞ :=
  let : MeasurableSpace A := ⊤
  measureETVDist p q

/-- Only caches that the simulated prefix can actually produce enter the next comparison. -/
theorem continue_tv {A B : Type} (p q : ProbComp A) (f g : A → ProbComp B) (a b : ℝ≥0∞)
    (hprefix : viewDistance p q ≤ a)
    (next : ∀ x ∈ support q, viewDistance (f x) (g x) ≤ b) :
    viewDistance (p >>= f) (q >>= g) ≤ a + b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  apply (measureETVDist_triangle _ (q >>= f) _).trans
  refine add_le_add ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans hprefix) ?_
  have h := measureETVDist_bind_bind_le_lintegral q f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => b) (ae_evalDist_of_forall_mem_support q next)
  simpa using h

theorem viewDistance_same {A : Type} (p : ProbComp A) : viewDistance p p = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self p

variable {B D P E Device : Type}
private abbrev Table (Device : Type) := Cache Key (FieldWord × Device)

/-- All four attempts carry the table even when an entry aborts. -/
def fourAttempts (bbs : ScalarRun Device (Option B)) (date : B → ScalarRun Device (Option D))
    (pm : B → D → ScalarRun Device (Option P))
    (device : B → D → P → ScalarRun Device (Option E)) :
    ScalarRun Device (Option (B × D × P × E)) := fun start => do
  let (ob,c₁) ← bbs.run start
  let some b := ob | return (none,c₁)
  let (od,c₂) ← (date b).run c₁
  let some d := od | return (none,c₂)
  let (op,c₃) ← (pm b d).run c₂
  let some p := op | return (none,c₃)
  let (oe,c₄) ← (device b d p).run c₃
  return (oe.map (fun e => (b,d,p,e)),c₄)

/-- The four losses add on the joint output and complete table, including early aborts. -/
theorem fourAttempts_tv (rb sb : ScalarRun Device (Option B)) (rd sd : B → ScalarRun Device (Option D))
    (rp sp : B → D → ScalarRun Device (Option P)) (re se : B → D → P → ScalarRun Device (Option E))
    (start : Table Device) (δB δD δP δE : ℝ≥0∞)
    (hB : viewDistance (rb.run start) (sb.run start) ≤ δB)
    (hD : ∀ b c₁, (some b,c₁) ∈ support (sb.run start) →
      viewDistance ((rd b).run c₁) ((sd b).run c₁) ≤ δD)
    (hP : ∀ b c₁, (some b,c₁) ∈ support (sb.run start) →
      ∀ d c₂, (some d,c₂) ∈ support ((sd b).run c₁) →
      viewDistance ((rp b d).run c₂) ((sp b d).run c₂) ≤ δP)
    (hE : ∀ b c₁, (some b,c₁) ∈ support (sb.run start) →
      ∀ d c₂, (some d,c₂) ∈ support ((sd b).run c₁) →
      ∀ p c₃, (some p,c₃) ∈ support ((sp b d).run c₂) →
      viewDistance ((re b d p).run c₃) ((se b d p).run c₃) ≤ δE) :
    viewDistance ((fourAttempts rb rd rp re).run start) ((fourAttempts sb sd sp se).run start) ≤
      δB + (δD + (δP + δE)) := by
  unfold fourAttempts StateT.run
  apply continue_tv _ _ _ _ _ _ hB
  rintro ⟨_ | b,c₁⟩ hb
  · rw [viewDistance_same]; exact bot_le
  · apply continue_tv _ _ _ _ _ _ (hD b c₁ hb)
    rintro ⟨_ | d,c₂⟩ hd
    · rw [viewDistance_same]; exact bot_le
    · apply continue_tv _ _ _ _ _ _ (hP b c₁ hb d c₂ hd)
      rintro ⟨_ | p,c₃⟩ hp
      · rw [viewDistance_same]; exact bot_le
      · let : MeasurableSpace (Option E × Table Device) := ⊤
        let : MeasurableSpace (Option (B × D × P × E) × Table Device) := ⊤
        exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans (hE b c₁ hb d c₂ hd p c₃ hp)

end DeviceBinding.AcceptedTranscript.G1
