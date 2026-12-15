-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicPrefix
import Socket.Credential.SetupMenu

/-! # Two witnesses chosen by one issuer and verifier

The observer sees honest setup, chooses the issuer key and both valid
credentials including signatures and predicate witnesses, and receives a
presentation of one of them. A single bit selects the side across calls.
The full observable history includes both choices, public statements,
observer states and all proofs. Each pair has identical public leakage.
This game concerns honest presentations on true inputs. It does not
simulate corrupt proof setup or invalid credentials. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Session Session.Visible
variable (d : Description)

abbrev Input := Values d × d.A × Parameters d.Aux

structure Query where
  statement : Stmt d
  issuer : d.PK
  holder : Bool → Input d
  ok : ∀ b, d.task.relation () (statement,issuer) (holder b)

def respond (b : Bool) (h : Params d) (q : Query d) :=
  d.protocol.prove h () (q.statement,q.issuer) (q.holder b)

def simulated (h : Params d) (q : Query d) :=
  d.protocol.simulate h () (q.statement,q.issuer)

variable {S : Type}
abbrev Play (S : Type) := Params d → List (Session.Visible.Round S (Query d) (Output d))
abbrev View (S : Type) := Params d × History S Unit (Query d) (Output d)

variable (play : Play d S) (start : Params d → S)

def experiment (b : Bool) : ProbComp (View d S) :=
  interact d.protocol.setup (respond d b) play start

def ideal : ProbComp (View d S) :=
  interact d.protocol.simulated (simulated d) play start

theorem single (q : Query d) (δ : ℝ≥0∞) (priv : d.protocol.Private δ) :
    tv (showWith d.protocol.setup (fun a => respond d false a q))
      (showWith d.protocol.setup (fun a => respond d true a q)) ≤ 2*δ := by
  let : MeasurableSpace (Params d × Output d) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (d.protocol.fake () (q.statement,q.issuer)) _).trans
    (add_le_add (priv () _ _ (q.ok false))
      ((measureETVDist_comm _ _).trans_le (priv () _ _ (q.ok true))))

/-- Precommit to a multiset of possible choices including repeats.
The schedule and actual selection may depend on all visible information.
Only paths through the right experiment need to respect the budget. -/
theorem menu (slots : List (Query d))
    (ok : ∀ a ∈ support d.protocol.setup,
      Allowed (respond d true) a (play a) (start a) slots)
    (δ : ℝ≥0∞) (priv : d.protocol.Private δ) :
    tv (experiment d play start false) (experiment d play start true) ≤
      cost slots (fun _ => 2*δ) :=
  reuse _ _ _ play start slots ok _ (fun q _ => single d q δ priv)

/-- A simulated history uses only the public statement and issuer
key to answer. Its setup may have a different distribution. -/
theorem menu_simulation (b : Bool) (slots : List (Query d))
    (ok : ∀ a ∈ support d.protocol.setup,
      Allowed (simulated d) a (play a) (start a) slots)
    (δ : ℝ≥0∞) (priv : d.protocol.Private δ) :
    tv (experiment d play start b) (ideal d play start) ≤
      cost slots (fun _ => δ + tv d.protocol.setup d.protocol.simulated) +
        tv d.protocol.setup d.protocol.simulated :=
  reuseDifferent _ _ _ _ play start slots ok _ (fun q _ => priv () _ _ (q.ok b))

theorem observe {V : Type} (decision : View d S → ProbComp V) {ε : ℝ≥0∞}
    (h : tv (experiment d play start false) (experiment d play start true) ≤ ε) :
    tv (experiment d play start false >>= decision)
      (experiment d play start true >>= decision) ≤ ε :=
  (postprocess _ _ decision).trans h

/-- A bound after fixing the public parameters needs no list of
preselected statements. Requests may depend on the complete history. -/
theorem atSetup (h : Params d) (ε : ℝ≥0∞)
    (bound : ∀ q, tv (respond d false h q) (respond d true h q) ≤ ε)
    (steps : List (Session.Visible.Round S (Query d) (Output d))) (s : S) :
    tv (run (answer (respond d false) h) steps s ())
      (run (answer (respond d true) h) steps s ()) ≤ steps.length * ε := by
  let permit : Query d → Unit → ℝ≥0∞ → Prop := fun _ _ z => z = ε
  refine Session.bounded _ _ permit ?_ steps s _ _ ?_
  · intro q _ e he
    change e = ε at he
    rw [he]
    let : MeasurableSpace (Output d) := ⊤
    let : MeasurableSpace (Output d × Unit) := ⊤
    exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (bound q)
  induction steps generalizing s with
  | nil => trivial
  | cons t ts ih =>
    intro q _
    refine ⟨ε,(ts.length : ℝ≥0∞) * ε,rfl,?_,fun out _ => ih _⟩
    simp [add_mul,add_comm]

theorem perSetup (ε : Params d → ℝ≥0∞)
    (bound : ∀ h ∈ support d.protocol.setup, ∀ q,
      tv (respond d false h q) (respond d true h q) ≤ ε h) :
    tv (experiment d play start false) (experiment d play start true) ≤
      average d.protocol.setup (fun h => (play h).length * ε h) := by
  unfold experiment interact
  rw [showWith_distance]
  exact average_mono _ _ _ fun h hh => atSetup d h (ε h) (bound h hh) _ _

/-- At zero error, fixed-input privacy for the joint public setup and
proof already supplies conditional equality for every true pair. -/
theorem exact_history (priv : d.protocol.Private 0) :
    experiment d play start false =ᵈ experiment d play start true := by
  have E := perSetup d play start (fun _ => 0) (by
    intro h hh q
    have H := single d q 0 priv
    rw [mul_zero] at H
    have sameAt := Commitment.supported_law d.protocol.setup
      (fun a => respond d false a q) (fun a => respond d true a q) (eq_of_zero H) h hh
    let : MeasurableSpace (Output d) := ⊤
    exact (measureETVDist_congr sameAt EvalDistEq.rfl).trans_le (same _).le)
  exact eq_of_zero (by simpa [Session.average] using E)

theorem exact_components (hide : d.c.PublicHiding)
    (localProofs : ∀ i, (d.point.methods i).proof.Private 0) :
    experiment d play start false =ᵈ experiment d play start true := by
  have H := Composite.privacy d.point.whole d.c
    (installed d.point.request d.c d.point.methods d.point.ports)
    d.dummy (fun _ => 0) localProofs hide
  simp only [Finset.sum_const_zero] at H
  exact exact_history d play start
    (private_view d.c d.verify d.phi d.core d.plugins d.dummy 0 H)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion
