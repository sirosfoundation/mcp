-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyTrialBound
import Socket.Credential.LimitedClients

/-! A bounded prior contains addresses from every role. When each
address determines the nonce even across roles, only one charge is
needed per cached cell. Retain the actual log and original response. -/

namespace Socket.Credential.Blocks
open OracleComp OracleSpec ENNReal Star MeasureTheory Rewinding
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem average_cost {α β : Type} (draw : ProbComp α) (next : α → ProbComp (β × ℕ))
    (c : ℝ≥0∞) (bound : ∀ a, expectedCalls (next a) ≤ c) :
    expectedCalls (draw >>= next) ≤ c := by
  let : MeasurableSpace α := ⊤
  rw [expectedCalls_bind]
  calc
    _ ≤ ∫⁻ _, c ∂𝒟[draw] := lintegral_mono bound
    _ = c * 𝒟[draw] Set.univ := lintegral_const _
    _ ≤ c := mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

private theorem charge {α β : Type} (draw : ProbComp α) (next : α → ProbComp β)
    (test : β → Prop) (bad : α → Prop) (c : ℝ≥0∞)
    (small : ∀ a ∈ support draw, ¬ bad a → Pr{let z ← next a}[test z] ≤ c) :
    Pr{let z ← draw >>= next}[test z] ≤ Pr{let a ← draw}[bad a] + c := by
  let visit := fun a : α => (pure a : ProbComp α)
  have check (a : α) (ha : a ∈ support draw) :
      Pr{let z ← next a}[test z] ≤ Pr{let b ← visit a}[bad b] + c +
        Pr{let _ ← visit a}[False] := by
    by_cases h : bad a
    · exact (prEvent_le_one _).trans (by simp [visit,h])
    · simpa [visit,h] using small a ha h
  simpa [visit] using prEvent_bind_le_add3 draw next visit visit test bad (fun _ => False) c check

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type}
    {H Chal Out St Log Nonce : Type}
    (key : Nonce → Out → Fin m → H)
    (start : ProbComp (St × Cache H Chal × Log))
    (P : St → Nonce → OracleComp (ProverSpec H Chal) Out)

def Occupied (σ : Cache H Chal) (n : Nonce) : Prop :=
  ∃ o i, (σ (key n o i)).isSome

theorem untouched (σ : Cache H Chal) (n : Nonce) (none : ¬ Occupied key σ n)
    (o : Out) : Clear (key n) σ o := by
  intro i
  by_contra clash
  exact none ⟨o,i,Option.isSome_iff_ne_none.mpr clash⟩

variable [SampleableType Nonce]
theorem prior [Fintype Nonce] (σ : Cache H Chal)
    (one : ∀ a b o u i j, key a o i = key b u j → a = b)
    (q₁ : ℕ) (size : CacheSize σ q₁) :
    Pr{let n ← $ᵗ Nonce}[Occupied key σ n] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce := by
  classical
  obtain ⟨l,len,covered⟩ := size
  let hit (a : H) (n : Nonce) := ∃ o i, key n o i = a
  have atMost (a : H) :
      Pr{let n ← $ᵗ Nonce}[hit a n] ≤ (1 : ℝ≥0∞) / Fintype.card Nonce := by
    rw [SampleableType.prEvent_uniformSample]
    refine ENNReal.div_le_div_right ?_ _
    norm_cast
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨o,i,hi⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨w,j,hj⟩ := (Finset.mem_filter.mp hv).2
    exact one _ _ o w i j (hi.trans hj.symm)
  calc
    _ ≤ Pr{let n ← $ᵗ Nonce}[∃ a ∈ l.toFinset, hit a n] := by
      refine prEvent_mono _ _ _ ?_
      rintro n ⟨o,i,h⟩
      exact ⟨_,List.mem_toFinset.mpr (covered _ h),o,i,rfl⟩
    _ ≤ ∑ a ∈ l.toFinset, Pr{let n ← $ᵗ Nonce}[hit a n] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _ ∈ l.toFinset, (1 : ℝ≥0∞) / Fintype.card Nonce :=
      Finset.sum_le_sum (fun a _ => atMost a)
    _ = (l.toFinset.card : ℝ≥0∞) / Fintype.card Nonce := by
      simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
    _ ≤ _ := ENNReal.div_le_div_right
      (by exact_mod_cast (List.toFinset_card_le l).trans len) _

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
    (V : Nonce → StarSetting m Stmt Proof Commit H Chal (Out × (Fin m → Chal)))
    (κ : Fin m → PairSlot Chal) (q : ℕ)
local notation "Packet" => (Out × (Fin m → Chal))

noncomputable def original : ProbComp (Log × Nonce × Packet) := do
  let (st,σ,log) ← start
  let n ← $ᵗ Nonce
  (fun z => (log,n,z)) <$> Decoration.original (key n) σ (P st n)

noncomputable def trial : ProbComp ((Log × Nonce × (Packet × Option (∀ i, Proof i))) × ℕ) := do
  let (st,σ,log) ← start
  let n ← $ᵗ Nonce
  (fun r => ((log,n,r.1),r.2)) <$> attempts (V n) κ (key n) σ (P st n) q

local notation "T" => trial key start P V κ q
local notation "O" => original key start P

def project (r : (Log × Nonce × (Packet × Option (∀ i, Proof i))) × ℕ) : Log × Nonce × Packet :=
  (r.1.1,r.1.2.1,r.1.2.2.1)

variable (correct : ∀ n o a i, (V n).hashOf i (o,a) = key n o i)
    (bound : ∀ st n, IsQueryBoundP (P st n) (· matches .inr _) q)
    {d ℓ : ℕ} (mult : ∀ n, HashMult (V n) d)
    (charges : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ)

include correct bound in
theorem prefix_law : project <$> T =ᵈ O := by
  simp only [original,trial,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := (marginal (V n) κ (key n) σ (P st n) q (correct n) (bound st n)).map
    (fun z => (log,n,z))
  rw [Functor.map_map] at law
  exact law

include mult in
theorem prefix_cost : expRuns T ≤ 1 + (d * (↑(q+m) + ↑m) : ℝ≥0∞) := by
  rw [expRuns_eq_expectedCalls,trial]
  refine average_cost _ _ _ fun ⟨st,σ,log⟩ => ?_
  refine average_cost _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun z => (log,n,z)), ← expRuns_eq_expectedCalls]
  exact budget (V n) κ (key n) σ (P st n) q (mult n)

include correct bound mult charges in
theorem prefix_missing [Fintype Nonce]
    (accept : Log → Nonce → Packet → Prop)
    (valid : ∀ log n o, accept log n o → (V n).accepts o o.2 = true)
    (one : ∀ a b o u i j, key a o i = key b u j → a = b)
    (q₁ : ℕ) (size : ∀ z ∈ support start, CacheSize z.2.1 q₁) :
    Pr{let r ← T}[accept r.1.1 r.1.2.1 r.1.2.2.1 ∧
        ¬ collected (V r.1.2.1) κ r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce + fee d q m ℓ (Fintype.card Chal) := by
  unfold trial
  refine prEvent_bind_le_of_support _ _ _ ?_
  rintro ⟨st,σ,log⟩ h
  refine le_trans ?_ (add_le_add (prior key σ one q₁ (size _ h)) le_rfl)
  refine charge _ _ _ _ _ ?_
  intro n _ skip
  rw [prEvent_map]
  refine le_trans ?_ (clear_missing (V n) κ (key n) σ (P st n) q (correct n) (bound st n)
    (mult n) charges (accept log n) (valid log n))
  exact prEvent_mono _ _ _ fun r bad =>
    ⟨⟨bad.1,untouched key σ n skip r.1.1.1⟩,bad.2⟩

end Socket.Credential.Blocks
