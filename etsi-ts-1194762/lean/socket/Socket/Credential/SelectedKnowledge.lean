-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectedProjection

/-! # Knowledge for a full presentation chosen after seeing public setup

A local reader may depend on the complete private coins of its own
projected prover, including the draws for other public parameters. No
such setup coins are given to the final reader or to the binding
reduction. One shared reconstruction kernel contributes one statistical
term. The binding client actually returns openings with distinct messages. -/

namespace Socket.Credential.Disclosure.Abstract.Selected

open Independent Session OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T
local notation "Draw" => Parameters S × Parameters Z
variable (e : Readers m T)

variable [DecidableEq F]

def report (z : Actual m b) := compareOpenings (active m b z.1) z.2

/-- This binding client receives the public commitment parameters.
It independently runs the remaining setup, the original prover and
the reconstructed readers. The challenge setup coins are unavailable. -/
def bindingClient (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let s ← packages (k.params u)
  let v ← k.reconstruct u s
  let t ← b.coins
  let x := (u,s,t)
  compareOpenings (active m b x) <$> packages (read m b e x v)

noncomputable def advantage :=
  Pr{let z ← Visible.showWith c.setup (bindingClient m b e)}[Win c z.1 z.2]

theorem binding_eq :
    (fun z => (z.1.1, report m b z)) <$> joint m c b e =
      Visible.showWith c.setup (bindingClient m b e) := by
  simp only [Visible.showWith,bindingClient,joint,Ceremony.reconstructed,evaluate,
    bind_assoc,bind_map_left,map_bind,Functor.map_map]
  rfl

theorem cover (z : Actual m b)
    (accepted : accepts m b z.1) (failure : ¬ succeeds m c b z) :
    anyMiss m c b z ∨ Win c z.1.1 (report m b z) := by
  let x := active m b z.1
  let o := sent b z.1
  by_cases all : ∀ i, Correct x c z.1.1 o.issuer o.commitments i (z.2 i)
  · exact Or.inr ((recover_or_binding x c _ _ _ z.2 all).resolve_left failure)
  · push Not at all
    obtain ⟨i,h⟩ := all
    exact Or.inl ⟨i,accepted i,h⟩

/-- An accepted output must be explained using the exact statement,
key, commitments and object chosen by this prover, or the experiment
charges a local error, one setup term, or the concrete binding game. -/
theorem knowledge :
    ((fun z => (z.1,sent b z.1)) <$> joint m c b e =ᵈ
      (fun x => (x,sent b x)) <$> original k c b) ∧
    Pr{let z ← joint m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
      (∑ i, localError m c b i (e i)) + k.fee c.setup + advantage m c b e := by
  refine ⟨retained_packet m c b e,?_⟩
  rw [advantage,← binding_eq m c b e,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans
    ((prEvent_or_le _ (anyMiss m c b) _).trans (add_le_add (errors m c b e) le_rfl))
  exact fun z h => cover m c b z h.1 h.2

theorem from_local (loss : Fin (P+1) → ℝ≥0∞)
    (projections : ∀ i, ∃ E : Reader m T i, localError m c b i E ≤ loss i) :
    ∃ r : Readers m T,
      (Sigma.fst <$> joint m c b r =ᵈ original k c b) ∧
      Pr{let z ← joint m c b r}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + k.fee c.setup + advantage m c b r := by
  choose r ok using projections
  exact ⟨r,retained m c b r,(knowledge m c b r).2.trans
    (add_le_add (add_le_add (Finset.sum_le_sum (fun i _ => ok i)) le_rfl) le_rfl)⟩

/-- In particular, if the public setup is the sampled randomness itself,
one needs no simulator for a trapdoor and pays no reconstruction fee. -/
theorem transparent (q : (i : Fin (P+1)) → ProbComp (S i))
    (scheme : Protocol F R U G PK A Context I L N P S S Y (Ceremony.publicDraw U q))
    (r : Readers scheme T) :
    Pr{let z ← joint scheme c b r}[accepts scheme b z.1 ∧ ¬ succeeds scheme c b z] ≤
      (∑ i, localError scheme c b i (r i)) + advantage scheme c b r := by
  have H := (knowledge scheme c b r).2
  rw [Ceremony.public_free,add_zero] at H
  exact H

end Socket.Credential.Disclosure.Abstract.Selected
