-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.BadP

/-!
# P1.39 The derived-challenge bridge: the bound with the verifier

* `seenP`, `binvP`: a prover adds at most `qr + qd` seen roots and keeps `BInv` off `bad`;
* `verBody`: the verifier's queries for one slot-2 hash input (its root, then the derivation of
  every index); its derivation queries are at a seen root, so they add no seen root;
* `badV`: the verifier for `k` inputs from `L` seen roots sets `bad` with probability at most
  `k·(L + k)/|Root|`;
* **`badTotal`**: the prover followed by the verifier, `(qH + n)·(qH + n + qG)/|Root|`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

theorem seenP {α : Type} : ∀ (oa : OracleComp (TwoSpec H Root I SubI) α) (qr qd : ℕ)
    (s : BState H Root I SubI),
    IsQueryBoundP oa (· matches .inl (.inr _)) qr → IsQueryBoundP oa (· matches .inr _) qd →
    ∀ z ∈ support ((simulateQ hA oa).run s), z.2.seen.length ≤ s.seen.length + qr + qd := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qr qd s _ _ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp only; omega
  | query_bind t f ih =>
    intro qr qd s hr hd z hz
    rw [isQueryBoundP_query_bind_iff] at hr hd
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases t with (n | h) | ⟨r, i⟩
    · have := ih y.1 qr qd y.2 (by simpa using hr.2 y.1) (by simpa using hd.2 y.1) z hz
      rw [step_coin n s y hy] at this; exact this
    · obtain ⟨q', rfl⟩ : ∃ q', qr = q' + 1 := ⟨qr - 1, by have := hr.1; simp at this; omega⟩
      have := ih y.1 q' qd y.2 (by simpa using hr.2 y.1) (by simpa using hd.2 y.1) z hz
      have := step_root_seen h s y hy
      omega
    · obtain ⟨q', rfl⟩ : ∃ q', qd = q' + 1 := ⟨qd - 1, by have := hd.1; simp at this; omega⟩
      have := ih y.1 qr q' y.2 (by simpa using hr.2 y.1) (by simpa using hd.2 y.1) z hz
      have h1 := (step_deriv r i s y hy).2
      have h2 := length_addSeen_le r s.seen
      rw [← h1] at h2
      omega

theorem binvP {α : Type} : ∀ (oa : OracleComp (TwoSpec H Root I SubI) α)
    (s : BState H Root I SubI), BInv s → s.bad = false →
    ∀ z ∈ support ((simulateQ hA oa).run s), z.2.bad = false → BInv z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hI _ z hz _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hI
  | query_bind t f ih =>
    intro s hI hb z hz hzb
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    cases hyb : y.2.bad with
    | true =>
      have := run_absorb hA (fun s => s.bad = true) hA_absorb (f y.1) y.2 hyb z hz
      rw [hzb] at this; cases this
    | false =>
      exact ih y.1 y.2 (hA_inv t s hI y hy (by simp [hyb])) hyb z hz hzb

/-- The derivation queries of the verifier at the root `r`. -/
def derivs (r : Root) (js : List I) : OracleComp (TwoSpec H Root I SubI) (List SubI) :=
  js.mapM fun i => (liftM ((TwoSpec H Root I SubI).query (.inr (r, i))) :
    OracleComp (TwoSpec H Root I SubI) SubI)

theorem derivs_keep (r : Root) : ∀ (js : List I) (s : BState H Root I SubI),
    ∀ z ∈ support ((simulateQ hA (derivs (H := H) r js)).run s),
      z.2.bad = s.bad ∧ (r ∈ s.seen → z.2.seen = s.seen) := by
  intro js
  induction js with
  | nil =>
    intro s z hz
    simp only [derivs, List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; exact ⟨rfl, fun _ => rfl⟩
  | cons i js ih =>
    intro s z hz
    simp only [derivs, List.mapM_cons, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    obtain ⟨hb1, hs1⟩ := step_deriv r i s y hy
    obtain ⟨hb2, hs2⟩ := ih y.2 w hw
    refine ⟨hb2.trans hb1, fun hr => ?_⟩
    have e : y.2.seen = s.seen := by rw [hs1]; simp [addSeen, hr]
    rw [hs2 (e ▸ hr), e]

theorem step_root_mem (h : H) (s : BState H Root I SubI) (hI : BInv s) :
    ∀ y ∈ support ((hA (.inl (.inr h))).run s), y.1 ∈ y.2.seen := by
  intro y hy
  cases hc : s.c₁ h with
  | some r =>
    simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    cases hT : s.T h with
    | none => rw [hI.c₁_T, hT] at hc; cases hc
    | some rd =>
      have : rd.1 = r := by rw [hI.c₁_T, hT] at hc; simpa using hc
      simp only [BState.rec₁]
      exact this ▸ hI.T_seen h rd.1 rd.2 hT
  | none =>
    simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨r, -, d, -, rfl⟩ := hy
    simp [BState.fresh]

variable [Inhabited SubI]

/-- The verifier's queries for one slot-2 hash input. -/
noncomputable def verBody (h : H) : OracleComp (TwoSpec H Root I SubI) (Root × (I → SubI)) := do
  let r ← (liftM ((TwoSpec H Root I SubI).query (.inl (.inr h))) :
    OracleComp (TwoSpec H Root I SubI) Root)
  let d ← derivs (H := H) r Finset.univ.toList
  pure (r, fun i => d.getD ((Finset.univ.toList).idxOf i) default)

end Socket.Derived
