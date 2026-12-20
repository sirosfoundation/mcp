-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CompositeExtraction

/-! # Independent proof systems yield a proof system for one credential

This is a finite quantitative theorem, parametrized by the admissible
classes of provers, extractors and commitment-binding programs. The
system-specific interpretations, tape representation and algorithm
closure are premises. No running-time model is assumed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Composite

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)

variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (d : ∀ i, Installed m c i (f i))
    (rules : ∀ i, Individual.Admissible Unit (S i) (U × X i) (Y i) (W i))
    (allowed : Individual.Admissible Unit (U × Parameters S) (I × PK)
      ((Fin N → G) × Parameters Y) (Witness m))

local notation "ad" => (fun i => Installed.toAdapter (d i))
local notation "rr" => singleRules (k := k) c rules
variable [DecidableEq F]

abbrev BindingProgram (U F R : Type) := U → ProbComp (Option (OpeningPair F R))

def Secure (permitted : BindingProgram U F R → Prop) (β : ℝ≥0∞) : Prop :=
  ∀ r, permitted r → Pr{let z ← Session.Visible.showWith c.setup r}[Win c z.1 z.2] ≤ β

/-- State program closure independently from the security estimates.
The target local programs have specified, structured tapes. The two
output programs are defined algorithms on their indicated inputs. -/
structure Closed (permitted : BindingProgram U F R → Prop) : Prop where
  localClient : ∀ T b, allowed.prover T b → ∀ i,
    (rules i).prover _ (projected m c (program b) ad i)
  jointReader : ∀ T b, allowed.prover T b → ∀ r,
    Admitted m c (program b) ad rr r →
      allowed.reader T b (extractor m b (build m c (program b) ad r))
  binds : ∀ T b, allowed.prover T b → ∀ r,
    Admitted m c (program b) ad rr r →
      permitted (binding m (program b) (build m c (program b) ad r))

variable {permitted : BindingProgram U F R → Prop} (β : ℝ≥0∞) (ε : Fin (P+1) → ℝ≥0∞)

def LocalGames : Prop :=
  ∀ i, ((f i).single (d i).proof.setup).Knowledge (pure ()) (rules i) (ε i)

theorem knowledge (ok : Closed m c d rules allowed permitted)
    (secure : Secure c permitted β)
    (localProofs : LocalGames m c d rules ε) :
    (task m c).Knowledge (pure ()) allowed ((∑ i, ε i) + β) := by
  intro T b hb
  obtain ⟨r,adm,_,fail⟩ :=
    singleKnowledge m c (program b) ad rules (fun i => (d i).proof.setup) ε
      (fun i => (d i).proof.independent) localProofs (ok.localClient T b hb)
  refine ⟨_,ok.jointReader T b hb r adm,?_⟩
  exact (extraction m c b _).trans
    (fail.trans (add_le_add le_rfl (secure _ (ok.binds T b hb r adm))))

/-- One verifier, relation, real and simulated setup. The simulator
can be fixed before any statement or witness is chosen. Knowledge
allows the prover to choose its statement after seeing real setup.
Privacy compares full joint views for each fixed true statement. -/
theorem compose (dummy : F) (δ : Fin (P+1) → ℝ≥0∞)
    (ok : Closed m c d rules allowed permitted)
    (secure : Secure c permitted β)
    (localProofs : LocalGames m c d rules ε)
    (honest : ∀ i, (d i).proof.Complete)
    (privateProofs : ∀ i, (d i).proof.Private (δ i))
    (hide : c.PublicHiding) :
    (protocol m c d dummy).Complete ∧
    (task m c).Knowledge (pure ()) allowed ((∑ i, ε i) + β) ∧
    (protocol m c d dummy).Private (∑ i, δ i) :=
  ⟨complete m c d dummy honest, knowledge m c d rules allowed β ε ok secure localProofs,
    privacy m c d dummy δ privateProofs hide⟩

theorem composeWithFailures (dummy : F) (δ η : Fin (P+1) → ℝ≥0∞)
    (ok : Closed m c d rules allowed permitted)
    (secure : Secure c permitted β)
    (localProofs : LocalGames m c d rules ε)
    (honest : ∀ i, (d i).proof.Failure (η i))
    (privateProofs : ∀ i, (d i).proof.Private (δ i))
    (hide : c.PublicHiding) :
    (protocol m c d dummy).Failure (∑ i, η i) ∧
    (task m c).Knowledge (pure ()) allowed ((∑ i, ε i) + β) ∧
    (protocol m c d dummy).Private (∑ i, δ i) :=
  ⟨failure m c d dummy η honest, knowledge m c d rules allowed β ε ok secure localProofs,
    privacy m c d dummy δ privateProofs hide⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Composite
