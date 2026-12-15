-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentProduct

/-! # Marginals do not determine the joint view

One bit is uniform. The other bit is that coin flipped iff the witness
is true. This tests the independence premise of the product theorem.
Equivalently, publishing the first bit as setup defeats a hiding test
that only inspects the marginal distribution of the second bit. -/

namespace Socket.Credential.CorrelatedCoins

open Independent OracleComp OracleSpec ENNReal MeasureTheory

def flip (w x : Bool) : Bool := if w then !x else x

def fair : ProbComp Bool := $ᵗ Bool

def shared (w : Bool) : ProbComp (Bool × Bool) :=
  (fun t => (t,flip w t)) <$> fair

def separate (w : Bool) : ProbComp (Bool × Bool) :=
  fair >>= fun x => Prod.mk x <$> (flip w <$> fair)

theorem uniform (w : Bool) : flip w <$> fair =ᵈ fair := by
  apply SampleableType.map_uniformSample_evalDistEq_of_bijective
  cases w
  · exact Function.bijective_id
  · exact Equiv.boolNot.bijective

theorem marginals (w : Bool) :
    (Prod.fst <$> shared w =ᵈ fair) ∧ (Prod.snd <$> shared w =ᵈ fair) := by
  unfold shared
  rw [Functor.map_map, Functor.map_map]
  constructor
  · change id <$> fair =ᵈ fair
    rw [id_map]
  · exact uniform w

theorem fresh (w : Bool) :
    separate w =ᵈ (fair >>= fun x => Prod.mk x <$> fair) :=
  EvalDistEq.bind_right fair (fun x => (uniform w).map (Prod.mk x))

theorem shared_distance : distance (shared false) (shared true) = 1 := by
  let : MeasurableSpace (Bool × Bool) := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h := prEvent_le_prEvent_add_measureETVDist (shared false) (shared true)
    (fun z => z.1 = z.2) Measurable.of_discrete
  have one : Pr{let z ← shared false}[z.1 = z.2] = 1 := by
    rw [shared,prEvent_map]
    exact (prEvent_eq_one_iff _ _).mpr (fun _ _ => rfl)
  have zero : Pr{let z ← shared true}[z.1 = z.2] = 0 := by
    rw [shared,prEvent_map]
    apply (prEvent_eq_zero_iff _ _).mpr
    intro x _
    cases x <;> decide
  rw [one,zero,zero_add] at h
  exact h

end Socket.Credential.CorrelatedCoins
