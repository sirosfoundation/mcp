-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalChallengeAdapter

/-! # Composition from individual knowledge games

The local game for a plugin is fixed independently of the credential
type. Replacement requires an adapter for the new inputs and a check
that the projected prover under the new core belongs to the local game.
The selected extractors must also belong to the stated reader classes.
The output identifies the actual binding client so its costs and
security assumptions can be checked separately. -/

namespace Socket.Credential.Disclosure.Abstract.Selected

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)


variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (a : ∀ i, Adapter m c i (f i))
    (eligible : ∀ i, Individual.Admissible U (S i) (X i) (Y i) (W i))

abbrev LocalExtractors (U T : Type) (S Z W : Fin (P+1) → Type) :=
  ∀ i, Individual.Extractor U (S i) (Parameters Z × T) (W i)

def build (r : LocalExtractors U T S Z W) : Readers m T :=
  fun i => (a i).reader (r i)

def Admitted (r : LocalExtractors U T S Z W) : Prop :=
  ∀ i, (eligible i).reader _ ((a i).prover b) (r i)

theorem localReaders (loss : Fin (P+1) → ℝ≥0∞)
    (know : ∀ i, (f i).Knowledge c.setup (eligible i) (loss i))
    (closed : ∀ i, (eligible i).prover _ ((a i).prover b)) :
    ∃ r : LocalExtractors U T S Z W,
      Admitted m c b a eligible r ∧
      ∀ i, localError m c b i (build m c a r i) ≤ loss i := by
  choose r ok using (fun i => know i _ _ (closed i))
  exact ⟨r,fun i => (ok i).1,fun i => ((a i).transfer b (r i)).trans (ok i).2⟩

variable [DecidableEq F]

/-- Every part of the proof uses the same original, including the
statement selected after all public parameters have been seen. -/
theorem individualKnowledge (loss : Fin (P+1) → ℝ≥0∞)
    (know : ∀ i, (f i).Knowledge c.setup (eligible i) (loss i))
    (closed : ∀ i, (eligible i).prover _ ((a i).prover b)) :
    ∃ r : LocalExtractors U T S Z W,
      let e := build m c a r
      Admitted m c b a eligible r ∧
      ((fun z => (z.1,sent b z.1)) <$> joint m c b e =ᵈ
        (fun x => (x,sent b x)) <$> original k c b) ∧
      Pr{let z ← joint m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + k.fee c.setup + advantage m c b e := by
  obtain ⟨r,ok,bounds⟩ := localReaders m c b a eligible loss know closed
  obtain ⟨law,failed⟩ := knowledge m c b (build m c a r)
  exact ⟨r,ok,law,failed.trans
    (add_le_add (add_le_add (Finset.sum_le_sum (fun i _ => bounds i)) le_rfl) le_rfl)⟩

theorem individualBound (loss : Fin (P+1) → ℝ≥0∞) (β : ℝ≥0∞)
    (know : ∀ i, (f i).Knowledge c.setup (eligible i) (loss i))
    (closed : ∀ i, (eligible i).prover _ ((a i).prover b))
    (binding : ∀ r, Admitted m c b a eligible r →
      advantage m c b (build m c a r) ≤ β) :
    ∃ r : LocalExtractors U T S Z W,
      let e := build m c a r
      Admitted m c b a eligible r ∧
      (Sigma.fst <$> joint m c b e =ᵈ original k c b) ∧
      Pr{let z ← joint m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + k.fee c.setup + β := by
  obtain ⟨r,ok,_,H⟩ := individualKnowledge m c b a eligible loss know closed
  exact ⟨r,ok,retained _ _ _ _,H.trans (add_le_add le_rfl (binding r ok))⟩

end Socket.Credential.Disclosure.Abstract.Selected
