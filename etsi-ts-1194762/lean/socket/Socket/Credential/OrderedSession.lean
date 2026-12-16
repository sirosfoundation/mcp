-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedTags
import Socket.Credential.OrderedCalls
import Socket.Credential.SessionOracle

/-! # Repeating the ordered verifier on one persistent table

The schedule, verifier and simulator are public and fixed for the session.
The same credential u feeds a fresh preparation program on each request.
Every time, the observer gets both table snapshots. The last snapshot is
the initial state of the next observer program, including after a refusal.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

structure Plan (Q F H R : Type) (A : ι → Type) where
  order : Q → List ι
  check : Q → Observer F A H R

structure Wallet (Q U W F H R : Type) (A : ι → Type) where
  prep : U → Q → Program H R (Option (F × W))
  prove : Q → Prover W F A H R

/-- This package receives the permitted public inputs via Q, the public
prefix and the current table. It must keep all previous answers on every
supported branch. The caller chooses it before varying the credential. -/
structure Simulator (Q F H R : Type) (A : ι → Type) where
  prep : Q → Cache H R → ProbComp (Shown F A H R)
  model : Q → Model F A H R
  retained : ∀ r σ, ∀ z ∈ support (prep r σ), Extends z.2 σ
  keep : ∀ r, Preserves (model r)

abbrev Delivery (F : Type) (A : ι → Type) (H R : Type) :=
  Shown F A H R × Option Bool

def splitReport (y : Report F A H R) : Delivery F A H R × Cache H R :=
  ((y.1,y.2.1),y.2.2)

variable [DecidableEq H] [SampleableType R]

def Wallet.start (w : Wallet Q U W F H R A) (u : U) (r : Q) (σ : Cache H R) :
    ProbComp (Private W F A H R) :=
  (fun z => (z.1.map (fun v => ((v.1,[]),v.2)),z.2)) <$>
    (simulateQ roImpl (w.prep u r)).run σ

variable (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A)

def held : Kernel Q (Cache H R) (Delivery F A H R) :=
  fun r σ => splitReport <$> real (p.check r) (w.prove r) (w.start u r σ) (p.order r)

def sample : Kernel Q (Cache H R) (Delivery F A H R) :=
  fun r σ => splitReport <$> ideal (p.check r) (b.model r) (b.prep r σ) (p.order r)

/-- The price is certified from matched local continuations and the
public preparation discrepancy. It need only be supplied after the
observer has sent the actual request and made its own table reads. -/
def Bill (r : Q) (σ : Cache H R) (price : ℝ≥0∞) : Prop :=
  ∃ (cost : Price F A H R) (δ : ι → ℝ≥0∞),
    (∀ past i, Next (p.order r) past i →
      Local (w.prove r) (b.model r) (process (w.prove r) (w.start u r σ) past)
        (visible (b.model r) (b.prep r σ) past) i (cost past i)) ∧
    (∀ past i, Next (p.order r) past i →
      average (visible (b.model r) (b.prep r σ) past) (fee (cost past i)) ≤ δ i) ∧
    tv (expose <$> w.start u r σ) (b.prep r σ) + ((p.order r).map δ).sum ≤ price

theorem uniform_bill (r : Q) (σ : Cache H R) (price : ℝ≥0∞) (δ : ι → ℝ≥0∞)
    (laws : ∀ past i, Next (p.order r) past i →
      Local (w.prove r) (b.model r) (process (w.prove r) (w.start u r σ) past)
        (visible (b.model r) (b.prep r σ) past) i (fun _ _ => δ i))
    (le : tv (expose <$> w.start u r σ) (b.prep r σ) + ((p.order r).map δ).sum ≤ price) :
    Bill p w u b r σ price := by
  refine ⟨fun _ i _ _ => δ i,δ,laws,?_,le⟩
  intro past i _
  refine average_le _ _ ?_
  rintro ⟨_ | x,τ⟩ _
  · exact zero_le
  · exact le_rfl

theorem one (r : Q) (σ : Cache H R) {price : ℝ≥0∞} (h : Bill p w u b r σ price) :
    tv (sample p b r σ) (held p w u r σ) ≤ price := by
  obtain ⟨cost,δ,laws,charges,le⟩ := h
  let : MeasurableSpace (Delivery F A H R × Cache H R) := ⊤
  rw [tv,measureETVDist_comm]
  exact (Independent.distance_map splitReport _ _).trans
    ((privacy (w.prove r) (b.model r) (w.start u r σ) (b.prep r σ)
      cost δ (p.check r) (p.order r) laws charges).trans le)

variable (rounds : List (Round S H R Q (Delivery F A H R))) (s : S) (σ : Cache H R)

/-- Outer charges are averaged on the real histories. The same holder
is used throughout. The local laws can include the current public
request's admissibility conditions in their hypotheses. -/
theorem expected_bound (price : Q → Cache H R → ℝ≥0∞)
    (path : OnPath (held p w u) (fun r t => Bill p w u b r t (price r t))
      (rounds.map Round.step) s σ) :
    tv (run (held p w u) (rounds.map Round.step) s σ)
       (run (sample p b) (rounds.map Round.step) s σ) ≤
      expected (held p w u) price (rounds.map Round.step) s σ := by
  let : MeasurableSpace (History S (Cache H R) Q (Delivery F A H R)) := ⊤
  rw [tv,measureETVDist_comm]
  exact (adaptive _ _ _ _ _).trans
    (charge_expected _ _ price _ (fun r t h => one p w u b r t h) _ _ _ path)

end Socket.Credential.Ordered.Repeated
