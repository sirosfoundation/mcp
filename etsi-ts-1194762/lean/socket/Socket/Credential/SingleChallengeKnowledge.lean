-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentChallenge
import Socket.Credential.AuxiliaryKnowledge

/-! # Chosen-statement recovery from independent single-system games

The local challenger supplies only the chosen system's own public
parameters. The local statement contains the commitment parameters.
The remaining public parameters are fields of the particular projected
prover's tape, not extra verifier inputs. The eligibility test below
specifies the exact representation of that tape and the reader. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T


variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (a : ∀ i, Adapter m c i (f i))
    (rules : ∀ i, Individual.Admissible Unit (S i) (U × X i) (Y i) (W i))

def singleRules (i : Fin (P+1)) :=
  Individual.Task.admissible (Independent.auxiliary c.setup k.params i) Prod.fst (rules i)

def projected (i : Fin (P+1)) :=
  Individual.Task.combined (Independent.auxiliary c.setup k.params i) Prod.fst
    (client m c b (a i))

/-- The extra coordinates in the prover's tape are outside the
local challenge. The local verifier checks the original public
statement using its own parameter only. -/
theorem oneSystem (i : Fin (P+1)) (q : ProbComp (S i)) (ε : ℝ≥0∞)
    (ind : ∀ u, (f i).setup u =ᵈ q)
    (know : ((f i).single q).Knowledge (pure ()) (rules i) ε) :
    (withOthers i (f i)).Knowledge (Independent.auxiliary c.setup k.params i)
      (singleRules (k := k) c rules i) ε :=
  Individual.Task.independent (Independent.auxiliary c.setup k.params i) Prod.fst
    (f i) q (rules i) ε (fun z => ind z.1) know

variable [DecidableEq F]

/-- The binding cost is that of an explicit reader and the projected
prover class is checked anew when changing the credential scheme. -/
theorem singleKnowledge (q : ∀ i, ProbComp (S i)) (loss : Fin (P+1) → ℝ≥0∞)
    (ind : ∀ i u, (f i).setup u =ᵈ q i)
    (know : ∀ i, ((f i).single (q i)).Knowledge (pure ()) (rules i) (loss i))
    (allowed : ∀ i, (rules i).prover _ (projected m c b a i)) :
    ∃ r : Extractors U T S W,
      let e := build m c b a r
      Admitted m c b a (singleRules (k := k) c rules) r ∧
      ((fun z => (z.1,sent b z.1)) <$> actual m c b e =ᵈ
        (fun x => (x,sent b x)) <$> original k c b) ∧
      Pr{let z ← actual m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + charge m c b e :=
  knowledge m c b a (singleRules (k := k) c rules) loss
    (fun i => oneSystem (k := k) c rules i (q i) (loss i) (ind i) (know i)) allowed

theorem singleBound (q : ∀ i, ProbComp (S i)) (loss : Fin (P+1) → ℝ≥0∞) (β : ℝ≥0∞)
    (ind : ∀ i u, (f i).setup u =ᵈ q i)
    (know : ∀ i, ((f i).single (q i)).Knowledge (pure ()) (rules i) (loss i))
    (allowed : ∀ i, (rules i).prover _ (projected m c b a i))
    (binding : ∀ r, Admitted m c b a (singleRules (k := k) c rules) r →
      charge m c b (build m c b a r) ≤ β) :
    ∃ r : Extractors U T S W,
      let e := build m c b a r
      Admitted m c b a (singleRules (k := k) c rules) r ∧
      ((fun z => (z.1,sent b z.1)) <$> actual m c b e =ᵈ
        (fun x => (x,sent b x)) <$> original k c b) ∧
      Pr{let z ← actual m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + β := by
  obtain ⟨r,ok,law,h⟩ := singleKnowledge m c b a rules q loss ind know allowed
  exact ⟨r,ok,law,h.trans (add_le_add le_rfl (binding r ok))⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side
