-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Agree

/-!
# P2.9 (S3′) Identical until bad, step by step

`run_agree_off_bad'`: as `Derived.run_agree_off_bad`, with the two handlers only required to give
the same probability to every event **off bad** at each step (they may differ on steps that set
`bad`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {ι : Type} {spec : OracleSpec ι} {S : Type}

/-- **Identical until bad, by events.** -/
theorem run_agree_off_bad' (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp))
    (bad Inv : S → Prop)
    (habs₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (habs₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (hagree : ∀ t s, Inv s → ¬ bad s → ∀ p : spec.Range t × S → Prop,
      Pr{let z ← (impl₁ t).run s}[p z ∧ ¬ bad z.2] = Pr{let z ← (impl₂ t).run s}[p z ∧ ¬ bad z.2])
    (hinv : ∀ t s, Inv s → ¬ bad s → ∀ z ∈ support ((impl₁ t).run s), ¬ bad z.2 → Inv z.2)
    {α : Type} : ∀ (oa : OracleComp spec α) (s : S), Inv s → ¬ bad s → ∀ p : α × S → Prop,
      Pr{let z ← (simulateQ impl₁ oa).run s}[p z ∧ ¬ bad z.2] =
        Pr{let z ← (simulateQ impl₂ oa).run s}[p z ∧ ¬ bad z.2] := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _ _ p; rfl
  | query_bind t f ih =>
    intro s hI hb p
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun z => ?_
    by_cases hbz : bad z.2
    · have h0 : ∀ (impl : QueryImpl spec (StateT S ProbComp)),
          (∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2) →
          Pr{let y ← (simulateQ impl (f z.1)).run z.2}[p y ∧ ¬ bad y.2] = 0 := by
        intro impl habs
        exact (prEvent_eq_zero_iff _ _).2 fun y hy h =>
          h.2 (Derived.run_absorb impl bad habs _ _ hbz y hy)
      rw [h0 impl₁ habs₁, h0 impl₂ habs₂, mul_zero, mul_zero]
    · have hz : Pr{let y ← (impl₁ t).run s}[y = z] = Pr{let y ← (impl₂ t).run s}[y = z] := by
        have := hagree t s hI hb (fun y => y = z)
        have e : ∀ (mx : ProbComp (spec.Range t × S)),
            Pr{let y ← mx}[y = z ∧ ¬ bad y.2] = Pr{let y ← mx}[y = z] := fun mx =>
          prEvent_congr _ _ _ fun y => ⟨fun h => h.1, fun h => ⟨h, h ▸ hbz⟩⟩
        rwa [e, e] at this
      rw [hz]
      by_cases hs : z ∈ support ((impl₁ t).run s)
      · rw [ih z.1 z.2 (hinv t s hI hb z hs hbz) hbz p]
      · have h0 : Pr{let y ← (impl₁ t).run s}[y = z] = 0 :=
          (prEvent_eq_zero_iff _ _).2 fun y hy h => hs (h ▸ hy)
        rw [← hz, h0, zero_mul, zero_mul]

end Socket
