-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyTrial

/-! A hidden credential gate may restrict success in the analysis.
No replay algorithm evaluates it. Charge contact on the original
submission, before making any claim of fresh responses. -/

namespace Socket.Credential.Blocks
open OracleComp OracleSpec ENNReal Star
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
local notation "Packet" => (Out × (Fin m → Chal))
variable (V : StarSetting m Stmt Proof Commit H Chal (Out × (Fin m → Chal)))
  (κ : Fin m → PairSlot Chal) (key : Out → Fin m → H)
  (σ : Cache H Chal) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
local notation "A" => Decoration.append key P
local notation "T" => attempts V κ key σ P q

def Clear (key : Out → Fin m → H) (σ : Cache H Chal) (o : Out) : Prop :=
  ∀ i, σ (key o i) = none

noncomputable def fee (d q m ℓ c : ℕ) : ℝ≥0∞ :=
  ((d * (↑(q+m) + ↑m)) * ℓ : ℝ≥0∞) / c

private theorem subtract {α : Type} (run : ProbComp α) (a b : α → Prop)
    (ε : ℝ≥0∞)
    (h : Pr{let z ← run}[a z] ≤ Pr{let z ← run}[a z ∧ b z] + ε) :
    Pr{let z ← run}[a z ∧ ¬ b z] ≤ ε := by
  have finite : Pr{let z ← run}[a z ∧ b z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run a b]
  exact h

variable (correct : ∀ o a i, V.hashOf i (o,a) = key o i)
    (bound : IsQueryBoundP P (· matches .inr _) q)
    {d ℓ : ℕ} (mult : HashMult V d)
    (charges : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ)
    (accept : (Out × (Fin m → Chal)) → Prop)
    (valid : ∀ o, accept o → V.accepts o o.2 = true)
include correct bound mult charges valid

theorem clear_missing :
    Pr{let r ← T}[(accept r.1.1 ∧ Clear key σ r.1.1.1) ∧
        ¬ collected V κ r.1.1 r.1.2] ≤ fee d q m ℓ (Fintype.card Chal) := by
  let W (o : Packet) := accept o ∧ Clear key σ o.1
  let E (o : Packet) (w : Fin m → Chal) := V.accepts o w = true ∧ W o
  have start := game2_le_starVerifyRun (restrictS V W) σ A E
    (fun o w h => by
      classical
      obtain ⟨h₁,h₂⟩ := h
      simp only [StarSetting.accepts,restrictS,Bool.and_eq_true] at h₁ ⊢
      exact ⟨⟨h₁.1,@decide_eq_true (W o) (Classical.propDecidable _) h₂⟩,h₁.2⟩)
  have same : game2 (restrictS V W) σ A = game2 V σ A := rfl
  rw [same, Decoration.append_law V _ correct, prEvent_map] at start
  have hq := isQueryBoundP_cacheFirst σ A (q+m) (appendBound key P q bound)
  have win := tsub_le_iff_right.mp
    (FirstAccepting.firstAcceptingPair V κ d ℓ mult charges
      (q+m) (simulateQ (cacheFirst σ) A) hq W).1
  rw [← Trace.forget_law,prEvent_map] at win
  refine subtract T (fun r => W r.1.1) (fun r => collected V κ r.1.1 r.1.2) _ ?_
  have law := (marginal V κ key σ P q correct bound).prEvent_eq W
  rw [prEvent_map] at law
  rw [law]
  refine le_trans (b := Pr{let z ← Decoration.original key σ P}[
    E z z.2 ∧ ∀ i, σ (V.hashOf i z) = none]) ?_ (start.trans (win.trans ?_))
  · apply prEvent_mono
    intro z h
    refine ⟨⟨valid z h.1,h⟩,?_⟩
    intro i
    exact (correct z.1 z.2 i).symm ▸ h.2 i
  · rw [attempts,prEvent_map]
    refine add_le_add ?_ le_rfl
    refine prEvent_mono_of_support _ _ _ ?_
    rintro r hr ⟨o,b,h,_,w,pairs⟩
    have eq := (Trace.same_original V κ (q+m) (simulateQ (cacheFirst σ) A) hr h).1
    change W r.1.1.1 ∧ collected V κ r.1.1.1 (r.1.2.map Prod.snd)
    change r.1.2 = some (o,b) at h
    rw [eq,h]
    exact ⟨w, b, rfl, pairs⟩

theorem missing :
    Pr{let r ← T}[accept r.1.1 ∧ ¬ collected V κ r.1.1 r.1.2] ≤
      Pr{let z ← Decoration.original key σ P}[accept z ∧ ¬ Clear key σ z.1] +
        fee d q m ℓ (Fintype.card Chal) := by
  have law := (marginal V κ key σ P q correct bound).prEvent_eq
    (fun z => accept z ∧ ¬ Clear key σ z.1)
  rw [prEvent_map] at law
  rw [← law]
  refine le_trans ?_ (add_le_add le_rfl
    (clear_missing V κ key σ P q correct bound mult charges accept valid))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  intro r h
  by_cases f : Clear key σ r.1.1.1
  · exact .inr ⟨⟨h.1,f⟩,h.2⟩
  · exact .inl ⟨h.1,f⟩

end Socket.Credential.Blocks
