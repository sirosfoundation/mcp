-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.JointLeakage
import Socket.Credential.PublicHiding

/-! # Leakage confined to auxiliary witnesses

Fix a request and the public verification key. The entire visible
auxiliary output has a specified joint distribution, conditional on
the public commitment setup. This output can depend on all auxiliary
witnesses but its conditional law must be unchanged by the opening tape.
Local proofs can depend on this output and use separate fresh coins.

For perfectly hiding commitments, the distinguishing advantage lies
between that of the visible auxiliary output (with public setup) and
the latter plus twice the sum of the local simulation errors.
This does not require the auxiliary witnesses to be independent of
the signed messages. Their correlation can be visible. -/

namespace Socket.Credential.Disclosure.Abstract.Leakage

open Independent OracleComp OracleSpec ENNReal MeasureTheory

variable {F R U G PK A Context T : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : Prover X R U G T S Y) (s : Simulator X U G T S Y)
    (pk : PK) (w : X.Witness) (pad : F)
    (out : U → PK → (∀ p, X.Aux p) → ProbComp T)

/-- One joint channel for all the auxiliaries. The law is specified
even if the implementation chooses an equivalent sampling algorithm. -/
def AuxiliaryChannel : Prop :=
  ∀ a ∈ support c.setup, ∀ v : X.Witness, X.Valid pk v →
    ∀ r ∈ support (c.tape N a), d.output a pk v r =ᵈ out a pk v.aux

def auxiliary :=
  c.setup >>= fun a => Prod.mk a <$> out a pk w.aux

/-- This sampler does not take a credential or any secret messages. -/
def padded (N : ℕ) (u : U) (t : T) : ProbComp (Visible N G T) :=
  (fun v => (v,t)) <$> (c.withDummy pad).zeros N u

def addCommitments (N : ℕ) (z : U × T) :=
  Prod.mk z.1 <$> padded c pad N z.1 z.2

private theorem padded_law (hide : c.PublicHiding) (a : U) (ha : a ∈ support c.setup) :
    view X c a w <$> c.tape N a =ᵈ (c.withDummy pad).zeros N a := by
  let : MeasurableSpace (Fin N → G) := ⊤
  have B := (c.withDummy pad).vector_hiding a (w.messages ∘ X.committed) (fun _ => 0)
    (fun j => ?_)
  · simp only [Finset.sum_const_zero, nonpos_iff_eq_zero] at B
    exact evalDistEq_iff_evalDist_eq.mpr ((measureETVDist_eq_zero_iff _ _).mp B)
  · let : MeasurableSpace G := ⊤
    exact ((measureETVDist_congr (c.public_dummy hide pad a ha (w.messages (X.committed j)))
      EvalDistEq.rfl).trans (distance_self _)).le

theorem visible_padded (channel : AuxiliaryChannel X c d pk out)
    (hide : c.PublicHiding) (ok : X.Valid pk w) (a : U) (ha : a ∈ support c.setup) :
    visibleLaw X c d pk a w =ᵈ (out a pk w.aux >>= padded c pad N a) := by
  unfold visibleLaw prepare
  rw [map_bind]
  refine EvalDistEq.trans (my := c.tape N a >>= fun r =>
    (fun t => (view X c a w r,t)) <$> out a pk w.aux) ?_ ?_
  · apply EvalDistEq.bind_congr_of_support
    intro r hr
    rw [Functor.map_map]
    exact (channel a ha w ok r hr).map (fun t => (view X c a w r,t))
  · simp only [map_eq_bind_pure_comp]
    refine (EvalDistEq.bind_bind_swap (c.tape N a) (out a pk w.aux)
      (fun r t => pure (view X c a w r,t))).trans ?_
    apply EvalDistEq.bind_right
    intro t
    have H := (padded_law X c w pad hide a ha).map (fun v => (v,t))
    rw [Functor.map_map,map_eq_bind_pure_comp] at H
    exact H

theorem front_padded (channel : AuxiliaryChannel X c d pk out)
    (hide : c.PublicHiding) (ok : X.Valid pk w) :
    front X c d pk w =ᵈ (auxiliary X c pk w out >>= addCommitments c pad N) := by
  rw [front,auxiliary,bind_assoc]
  apply EvalDistEq.bind_congr_of_support
  intro a ha
  have K := (visible_padded X c d pk w pad out channel hide ok a ha).map (Prod.mk a)
  rw [map_bind] at K
  rw [bind_map_left]
  exact K


theorem discard_padding (p : ProbComp (U × T)) :
    (fun z => (z.1,z.2.2)) <$> (p >>= addCommitments c pad N) =ᵈ p := by
  rw [map_bind]
  conv_rhs => rw [← bind_pure p]
  apply EvalDistEq.bind_right
  intro z q
  rw [addCommitments, padded, prEvent_map, prEvent_map, prEvent_map]
  by_cases h : q z <;> simp [h]

include pad in
theorem auxiliary_distance (w' : X.Witness) (channel : AuxiliaryChannel X c d pk out)
    (hide : c.PublicHiding) (ok : X.Valid pk w) (ok' : X.Valid pk w') :
    distance (front X c d pk w) (front X c d pk w') =
      distance (auxiliary X c pk w out) (auxiliary X c pk w' out) := by
  let : MeasurableSpace (U × T) := ⊤
  let : MeasurableSpace (U × Visible N G T) := ⊤
  have K := measureETVDist_congr (front_padded X c d pk w pad out channel hide ok)
    (front_padded X c d pk w' pad out channel hide ok')
  refine K.trans (le_antisymm (measureETVDist_bind_le _ _ _ Measurable.of_discrete) ?_)
  exact (measureETVDist_congr (discard_padding (N := N) c pad _).symm
    (discard_padding (N := N) c pad _).symm).trans_le (distance_map _ _ _)

/-- The visible joint auxiliary channel determines a lower bound as
well as the leading term of the upper bound. Even with perfect local
simulation the joint channel may itself identify the holder. -/
theorem auxiliary_bounds (pad : F) (w' : X.Witness) (δ : Fin (P+1) → ℝ≥0∞)
    (channel : AuxiliaryChannel X c d pk out) (hide : c.PublicHiding)
    (ok : X.Valid pk w) (ok' : X.Valid pk w')
    (localSim : ∀ a ∈ support c.setup, LocalSimulation X c d s pk a δ) :
    let a := distance (auxiliary X c pk w out) (auxiliary X c pk w' out)
    let b := distance (real X c d pk w) (real X c d pk w')
    a ≤ b ∧ b ≤ a + 2 * ∑ i, δ i := by
  have h := two_views X c d s pk w w' δ ok ok' localSim
  rw [auxiliary_distance X c d pk w pad out w' channel hide ok ok'] at h
  exact h


/-- The caller supplies one sampler for the joint auxiliary output,
independent of the hidden witness. Charge its error once. -/
theorem simulate_auxiliary (δ : Fin (P+1) → ℝ≥0∞) (ε : ℝ≥0∞) (info : U → ProbComp T)
    (channel : AuxiliaryChannel X c d pk out) (hide : c.PublicHiding)
    (ok : X.Valid pk w) (localSim : ∀ a ∈ support c.setup, LocalSimulation X c d s pk a δ)
    (available : distance (auxiliary X c pk w out)
      (c.setup >>= fun a => Prod.mk a <$> info a) ≤ ε) :
    distance (real X c d pk w) (simulate X s pk
      (fun a => info a >>= padded c pad N a) c.setup) ≤ (∑ i, δ i) + ε := by
  let : MeasurableSpace (U × T) := ⊤
  let : MeasurableSpace (U × Visible N G T) := ⊤
  let : MeasurableSpace (U × Visible N G T × (∀ i, Pack S Y i)) := ⊤
  let v : U → ProbComp (Visible N G T) := fun a => info a >>= padded c pad N a
  have K : (c.setup >>= fun a => Prod.mk a <$> v a) =
      ((c.setup >>= fun a => Prod.mk a <$> info a) >>= addCommitments c pad N) := by
    simp only [v,map_bind,bind_assoc,bind_map_left,addCommitments]
  have B := privacy X c d s pk w δ 0 (fun a => visibleLaw X c d pk a w)
    ok localSim (fun _ _ => (distance_self _).le)
  rw [add_zero] at B
  refine (measureETVDist_triangle _ _ _).trans (add_le_add B ?_)
  rw [measureETVDist_congr (conditional_law X s pk (fun a => visibleLaw X c d pk a w) c.setup)
    (conditional_law X s pk v c.setup)]
  refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
  rw [K]
  refine (measureETVDist_congr (front_padded X c d pk w pad out channel hide ok)
    EvalDistEq.rfl).trans_le ?_
  exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans available

end Socket.Credential.Disclosure.Abstract.Leakage
