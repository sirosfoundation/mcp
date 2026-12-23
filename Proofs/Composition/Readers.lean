-- SPDX-License-Identifier: Apache-2.0
import Spec.Composition.Readers
import Proofs.Recovery.Issuance

namespace Proofs.Composition
open Spec OracleComp OracleSpec ENNReal

variable {n : ℕ} {g : Fin n → Game} {b : Binding} {j : Game} {a : Issuance}
    {ε : Fin n → ℝ≥0∞} {β : ℝ≥0∞}

/-- No independence between missed events is needed. The comparison
is made once for the chosen tuple of admissible readers. -/
theorem readers (d : Reading g b) (aligned : d.Aligned) (closed : d.Closed)
    (know : ∀ i, (g i).Knowledge (ε i)) (binding : b.Secure β) :
    ∃ r, d.Allowed r ∧ d.error r ≤ (∑ i, ε i) + β := by
  choose r ok using fun i => know i _ _ (closed.1 i)
  have allow : d.Allowed r := fun i => (ok i).1
  refine ⟨r, allow, ?_⟩
  have fee := binding _ (closed.2 r allow)
  rw [← aligned.2.2 r] at fee
  refine (prEvent_mono _ _ _ aligned.1).trans ((prEvent_or_le _ _ _).trans ?_)
  refine add_le_add ((prEvent_exists_le _ _).trans ?_) fee
  exact Finset.sum_le_sum fun i _ => (aligned.2.1 r i).trans (ok i).2

theorem knowledge (p : PublicReading g b j) (ok : p.Sound)
    (know : ∀ i, (g i).Knowledge (ε i)) (binding : b.Secure β) :
    j.Knowledge ((∑ i, ε i) + β) := by
  intro T q hq
  obtain ⟨aligned,closed,out⟩ := ok T q hq
  obtain ⟨r,allowed,bound⟩ := readers _ aligned closed know binding
  exact ⟨_,(out r allowed).1,(out r allowed).2.trans bound⟩

/-- The selected readers are fixed before any setup, interaction or nonce.
Keep both their permission and the loss of the actual restored answer. -/
theorem issuance (p : IssuedReading g b a) (ok : p.Sound)
    (know : ∀ i, (g i).Knowledge (ε i)) (binding : b.Secure β)
    {s : ℕ} (cap : a.calls s) :
    ∃ r, p.trial.Allowed r ∧ a.Logged ((∑ i, ε i) + β) s (p.output r) := by
  obtain ⟨aligned,closed,account,out⟩ := ok
  obtain ⟨r,allowed,bound⟩ := readers _ aligned closed know binding
  exact ⟨r,allowed,attribution account _ ((out r).trans bound) cap⟩

end Proofs.Composition
