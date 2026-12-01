-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Bad

/-!
# P1.38 The derived-challenge bridge: the bound for the prover

* **`badP`**: at most `qr` root queries and `qd` derivation queries from a state with `L` seen
  roots and `bad` unset set `bad` with probability at most `qr·(L + qr + qd)/|Root|`;
* `seenP`: they add at most `qr + qd` seen roots;
* `binvP`: they keep `BInv` off `bad`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

/-- **The bad event of the prover.** -/
theorem badP [Fintype Root] {α : Type} : ∀ (oa : OracleComp (TwoSpec H Root I SubI) α)
    (qr qd : ℕ) (s : BState H Root I SubI),
    IsQueryBoundP oa (· matches .inl (.inr _)) qr → IsQueryBoundP oa (· matches .inr _) qd →
    s.bad = false →
    Pr{let z ← (simulateQ hA oa).run s}[z.2.bad = true] ≤
      ((qr * (s.seen.length + qr + qd) : ℕ) : ℝ≥0∞) / Fintype.card Root := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qr qd s _ _ hb
    simp [hb]
  | query_bind t f ih =>
    intro qr qd s hr hd hb
    rw [isQueryBoundP_query_bind_iff] at hr hd
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with (n | h) | ⟨r, i⟩
    · refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.2.bad = true) _
        (ε := ((qr * (s.seen.length + qr + qd) : ℕ) : ℝ≥0∞) / Fintype.card Root)
        fun z hz hzb => ?_).trans ?_
      · rw [step_coin n s z hz]
        exact ih z.1 qr qd s (by simpa using hr.2 z.1) (by simpa using hd.2 z.1) hb
      · refine le_of_eq ?_
        have h0 : Pr{let z ← (hA (.inl (.inl n))).run s}[z.2.bad = true] = 0 :=
          (prEvent_eq_zero_iff _ _).2 fun z hz h => by rw [step_coin n s z hz, hb] at h; cases h
        rw [h0, zero_add]
    · obtain ⟨q', rfl⟩ : ∃ q', qr = q' + 1 := ⟨qr - 1, by have := hr.1; simp at this; omega⟩
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.2.bad = true) _
        (ε := ((q' * (s.seen.length + 1 + q' + qd) : ℕ) : ℝ≥0∞) / Fintype.card Root)
        fun z hz hzb => ?_).trans ?_
      · refine (ih z.1 q' qd z.2 (by simpa using hr.2 z.1) (by simpa using hd.2 z.1)
          (by simpa using hzb)).trans ?_
        refine ENNReal.div_le_div_right ?_ _
        have := step_root_seen h s z hz
        exact_mod_cast Nat.mul_le_mul_left _ (by omega)
      · refine (add_le_add (step_root_bad h s hb) le_rfl).trans ?_
        rw [ENNReal.div_add_div_same]
        refine ENNReal.div_le_div_right ?_ _
        norm_cast
        nlinarith
    · obtain ⟨q', rfl⟩ : ∃ q', qd = q' + 1 := ⟨qd - 1, by have := hd.1; simp at this; omega⟩
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.2.bad = true) _
        (ε := ((qr * (s.seen.length + 1 + qr + q') : ℕ) : ℝ≥0∞) / Fintype.card Root)
        fun z hz hzb => ?_).trans ?_
      · refine (ih z.1 qr q' z.2 (by simpa using hr.2 z.1) (by simpa using hd.2 z.1)
          (by simpa using hzb)).trans ?_
        refine ENNReal.div_le_div_right ?_ _
        have := (step_deriv r i s z hz).2
        have hl := length_addSeen_le r s.seen
        rw [← this] at hl
        exact_mod_cast Nat.mul_le_mul_left _ (by omega)
      · have h0 : Pr{let z ← (hA (.inr (r, i))).run s}[z.2.bad = true] = 0 :=
          (prEvent_eq_zero_iff _ _).2 fun z hz h => by
            rw [(step_deriv r i s z hz).1, hb] at h; cases h
        rw [h0, zero_add]
        refine ENNReal.div_le_div_right ?_ _
        norm_cast
        exact le_of_eq (by ring)

end Socket.Derived
