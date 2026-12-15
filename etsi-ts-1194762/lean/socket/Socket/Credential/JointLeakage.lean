-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractCommitment

/-! # Statistical simulation with a visible joint output

A restricted form of the question in Vision, §3.1, Remark 1.
The visible value may be correlated across components and with
the commitments. Its joint law with those commitments is charged.
The local proofs use separate coins after fixing this preparation.
Real and simulated public parameters are generated before preparation.
The simulator receives the allowed public data, never the openings.

A small error bound requires an independent argument about what the
visible data reveal. Locally hiding each projection does not suffice.
This theorem does not establish unlinkability of those data. -/

namespace Socket.Credential.Disclosure.Abstract.Leakage

open Independent OracleComp OracleSpec ENNReal MeasureTheory

variable {F R U G PK A Context T : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}

/-- The public output T is shared across the proofs. Its generation is
independent of the local setup coins. The proof algorithms can use it. -/
structure Prover (R U G T : Type) (S Y : Fin (P+1) → Type) where
  params : U → ∀ i, ProbComp (S i)
  output : U → PK → X.Witness → (Fin N → R) → ProbComp T
  prove : U → PK → T → (i : Fin (P+1)) → S i → X.Inputs G i →
    (Fin (X.arity i) → F × R) → X.Secret i → ProbComp (Y i)

structure Simulator (U G T : Type) (S Y : Fin (P+1) → Type) where
  params : U → ∀ i, ProbComp (S i)
  prove : U → PK → T → (i : Fin (P+1)) → S i → X.Inputs G i → ProbComp (Y i)

abbrev Visible (N : ℕ) (G T : Type) := (Fin N → G) × T

variable (d : Prover X R U G T S Y) (s : Simulator X U G T S Y)
    (pk : PK) (u : U) (w : X.Witness)

def prepare : ProbComp ((Fin N → R) × T) :=
  c.tape N u >>= fun r => Prod.mk r <$> d.output u pk w r

def publish (z : (Fin N → R) × T) : Visible N G T :=
  (view X c u w z.1,z.2)

def visibleLaw := publish (T := T) X c u w <$> prepare X c d pk u w

def actual (z : (Fin N → R) × T) (i : Fin (P+1)) (a : S i) :=
  d.prove u pk z.2 i a (X.publicInput i (view X c u w z.1))
    (openings X w z.1 i) (X.secrets w i)

def fake (z : Visible N G T) (i : Fin (P+1)) (a : S i) :=
  s.prove u pk z.2 i a (X.publicInput i z.1)

def realAt :=
  twoStage (d.params u) (prepare X c d pk u w) (publish X c u w) (actual X c d pk u w)

def simulateAt (publicData : ProbComp (Visible N G T)) :=
  twoStage (s.params u) publicData id (fake X s pk u)

/-- One error test per component, only on the reachable local data.
The same simulator must work for all witnesses under comparison. -/
def LocalSimulation (δ : Fin (P+1) → ℝ≥0∞) : Prop :=
  ∀ witness : X.Witness, X.Valid pk witness →
    ∀ z ∈ support (prepare X c d pk u witness), ∀ i,
    distance (packet (d.params u i) (actual X c d pk u witness z i))
      (packet (s.params u i) (fake X s pk u (publish X c u witness z) i)) ≤ δ i

theorem simulate_joint (δ : Fin (P+1) → ℝ≥0∞) (cost : ℝ≥0∞)
    (publicData : ProbComp (Visible N G T))
    (h : X.Valid pk w) (localSim : LocalSimulation X c d s pk u δ)
    (visible : distance (visibleLaw X c d pk u w) publicData ≤ cost) :
    distance (realAt X c d pk u w) (simulateAt X s pk u publicData) ≤ (∑ i, δ i) + cost :=
  twoStage_privacy _ _ _ _ _ _ _ _ δ visible (localSim w h)

/-- The simulated preparation may use a joint public sampler. -/
def real := c.setup >>= fun a => Prod.mk a <$> realAt X c d pk a w

def simulate (publicData : U → ProbComp (Visible N G T)) (setup : ProbComp U) :=
  setup >>= fun a => Prod.mk a <$> simulateAt X s pk a (publicData a)

theorem privacy (δ : Fin (P+1) → ℝ≥0∞) (cost : ℝ≥0∞)
    (publicData : U → ProbComp (Visible N G T))
    (h : X.Valid pk w) (localSim : ∀ a ∈ support c.setup, LocalSimulation X c d s pk a δ)
    (visible : ∀ a ∈ support c.setup, distance (visibleLaw X c d pk a w) (publicData a) ≤ cost) :
    distance (real X c d pk w) (simulate X s pk publicData c.setup) ≤ (∑ i, δ i) + cost := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSpace (U × Visible N G T × (∀ i, Pack S Y i)) := ⊤
  have bound := measureETVDist_bind_bind_le_lintegral c.setup
    (fun a => Prod.mk a <$> realAt X c d pk a w)
    (fun a => Prod.mk a <$> simulateAt X s pk a (publicData a))
    Measurable.of_discrete Measurable.of_discrete (fun _ => (∑ i, δ i) + cost)
    (ae_evalDist_of_forall_mem_support c.setup fun a ha =>
      (distance_map _ _ _).trans (simulate_joint X c d s pk a w δ cost (publicData a)
        h (localSim a ha) (visible a ha)))
  simp at bound
  exact bound


/-- Retain the public parameters for commitments and all observable
preparation data, including every commitment in its original order. -/
def front :=
  c.setup >>= fun a => Prod.mk a <$> visibleLaw X c d pk a w

private theorem first_stage {V W : Type} {n : ℕ} {S Y : Fin n → Type}
    (params : ∀ i, ProbComp (S i)) (tape : ProbComp W) (f : W → V)
    (k : W → ∀ i, S i → ProbComp (Y i)) :
    Prod.fst <$> twoStage params tape f k =ᵈ f <$> tape := by
  refine ((twoStage_law params tape f k).map Prod.fst).trans ?_
  rw [map_bind]
  simp only [Functor.map_map]
  conv_rhs => rw [map_eq_bind_pure_comp]
  apply EvalDistEq.bind_right
  intro t p
  rw [prEvent_map,Function.comp_apply]
  by_cases h : p (f t) <;> simp [h]

theorem observe :
    (fun z => (z.1,z.2.1)) <$> real X c d pk w =ᵈ front X c d pk w := by
  rw [real,front,map_bind]
  apply EvalDistEq.bind_right
  intro a
  have E := (first_stage (d.params a) (prepare X c d pk a w)
    (publish X c a w) (actual X c d pk a w)).map (Prod.mk a)
  rw [Functor.map_map] at E ⊢
  exact E

/-- Keeping the caller-supplied preparation gives a comparison hybrid.
This does not require the simulator to generate that particular law. -/
def extendView (z : U × Visible N G T) := do
  let a := z.1
  let y ← together (s.params a) (fake X s pk a z.2)
  pure (a,z.2,y)

theorem conditional_law (publicData : U → ProbComp (Visible N G T)) (setup : ProbComp U) :
    simulate X s pk publicData setup =ᵈ
      ((setup >>= fun a => Prod.mk a <$> publicData a) >>= extendView X s pk) := by
  rw [simulate,bind_assoc]
  apply EvalDistEq.bind_right
  intro a
  rw [bind_map_left]
  refine ((twoStage_law (s.params a) (publicData a) id (fake X s pk a)).map (Prod.mk a)).trans ?_
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro v
  simp only [extendView,Functor.map_map]
  rw [map_eq_bind_pure_comp]
  rfl

/-- The gap between two full views lies between the gap on public
preparations and that gap plus two local simulation allowances. -/
theorem two_views (w' : X.Witness) (δ : Fin (P+1) → ℝ≥0∞)
    (hw : X.Valid pk w) (hw' : X.Valid pk w')
    (localSim : ∀ a ∈ support c.setup, LocalSimulation X c d s pk a δ) :
    let a := distance (front X c d pk w) (front X c d pk w')
    let b := distance (real X c d pk w) (real X c d pk w')
    a ≤ b ∧ b ≤ a + 2 * ∑ i, δ i := by
  let : MeasurableSpace (U × Visible N G T) := ⊤
  let : MeasurableSpace (U × Visible N G T × (∀ i, Pack S Y i)) := ⊤
  have compare (v : X.Witness) (ok : X.Valid pk v) :
      distance (real X c d pk v) (front X c d pk v >>= extendView X s pk) ≤ ∑ i, δ i := by
    have sim := privacy X c d s pk v δ 0 (fun a => visibleLaw X c d pk a v)
      ok localSim (fun _ _ => (distance_self _).le)
    rw [add_zero] at sim
    exact (measureETVDist_congr EvalDistEq.rfl
      (conditional_law X s pk (fun a => visibleLaw X c d pk a v) c.setup).symm).trans_le sim
  refine ⟨?_,?_⟩
  · exact (measureETVDist_congr (observe X c d pk w).symm
      (observe X c d pk w').symm).trans_le (distance_map _ _ _)
  · refine (measureETVDist_triangle _ (front X c d pk w >>= extendView X s pk) _).trans ?_
    have middle := measureETVDist_bind_le (front X c d pk w) (front X c d pk w')
      (extendView X s pk) Measurable.of_discrete
    have final := (measureETVDist_comm _ _).trans_le (compare w' hw')
    have step := (measureETVDist_triangle _ _ _).trans (add_le_add middle final)
    refine (add_le_add (compare w hw) step).trans ?_
    rw [two_mul,add_left_comm]
    exact le_rfl

end Socket.Credential.Disclosure.Abstract.Leakage
