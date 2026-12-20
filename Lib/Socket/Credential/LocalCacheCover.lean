-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalCache
import Socket.Prover

/-! # Charging distinct potentially occupied cells

The cover need only include old cells that could be visited by the
fresh program. A cell can be read repeatedly, adaptively and even on
a path that rejects. The marginal charge counts that cell once. -/

namespace Socket.Credential.LocalCache
open OracleComp OracleSpec ENNReal
open OracleObservation (Program)

variable {A H R : Type} [DecidableEq H] [SampleableType R]
    (P : Program H R A) (σ : Cache H R)

def Covers (c : Finset H) : Prop :=
  ∀ z ∈ support (fresh P), ∀ x, (σ x).isSome → (z.2 x).isSome → x ∈ c

noncomputable def visit (x : H) : ℝ≥0∞ :=
  Pr{let z ← fresh P}[(z.2 x).isSome]

theorem charge_le_sum (c : Finset H) (cover : Covers P σ c) :
    charge P σ ≤ ∑ x ∈ c, visit P x := by
  calc charge P σ ≤ Pr{let z ← fresh P}[∃ x ∈ c, (z.2 x).isSome] := by
        apply prEvent_mono_of_support
        rintro z hz ⟨x,old,hit⟩
        exact ⟨x,cover z hz x old hit,hit⟩
    _ ≤ _ := prEvent_exists_finset_le _ _ _

theorem charge_le_card (c : Finset H) (cover : Covers P σ c)
    {β : ℝ≥0∞} (per : ∀ x ∈ c, visit P x ≤ β) :
    charge P σ ≤ c.card * β := by
  refine (charge_le_sum P σ c cover).trans ((Finset.sum_le_sum per).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem charge_le_size {m : ℕ} (size : CacheSize σ m)
    {β : ℝ≥0∞} (per : ∀ x, visit P x ≤ β) :
    charge P σ ≤ m * β := by
  obtain ⟨l,h,cover⟩ := size
  refine (charge_le_card P σ l.toFinset
    (fun _ _ x old _ => List.mem_toFinset.mpr (cover x old)) (fun x _ => per x)).trans ?_
  gcongr
  exact_mod_cast (List.toFinset_card_le l).trans h

theorem charge_zero (clear : ∀ z ∈ support (fresh P), ¬ Touch σ z.2) : charge P σ = 0 :=
  (prEvent_eq_zero_iff _ _).mpr clear

theorem bounded (S : ProbComp (A × Cache H R)) {δ β : ℝ≥0∞}
    (h : Session.tv (fresh P) S ≤ δ) {m : ℕ} (size : CacheSize σ m)
    (per : ∀ x, visit P x ≤ β) :
    Session.tv ((simulateQ roImpl P).run σ) (attach σ <$> S) ≤ δ + m * β :=
  (simulate P σ S h).trans (add_le_add le_rfl (charge_le_size P σ size per))

theorem exact (S : ProbComp (A × Cache H R))
    (h : Session.tv (fresh P) S ≤ 0)
    (clear : ∀ z ∈ support (fresh P), ¬ Touch σ z.2) :
    (simulateQ roImpl P).run σ =ᵈ (attach σ <$> S) := by
  apply Session.eq_of_zero
  simpa only [charge_zero P σ clear,add_zero] using simulate P σ S h

end Socket.Credential.LocalCache
