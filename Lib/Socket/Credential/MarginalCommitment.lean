-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedVisibleCommitment

/-! # Perfect binding and hiding the commitment alone do not suffice

A one-bit test of the privacy hypothesis. The public parameter is
uniform, and the empty opening tape is unique. The parameter together
with the commitment determines the message. The credential relation
here is deliberately trivial. No signature security is claimed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def flip (u b : Bool) : Bool := if b then !u else u

def commitment : Commitment Bool Unit Bool Bool where
  setup := $ᵗ Bool
  coins _ := pure ()
  apply u b _ := flip u b
  dummy _ := $ᵗ Bool

theorem decode (u b : Bool) : flip u (flip u b) = b := by
  cases u <;> cases b <;> rfl

theorem marginal (b : Bool) :
    (do let u ← commitment.setup
        commitment.apply u b <$> commitment.coins u) =ᵈ ($ᵗ Bool) := by
  have H : Function.Bijective (fun u => flip u b) := by
    cases b
    · exact Function.bijective_id
    · exact Equiv.boolNot.bijective
  simpa only [commitment,pure_bind,map_eq_bind_pure_comp,Function.comp_def]
    using SampleableType.map_uniformSample_evalDistEq_of_bijective H

theorem binding (u : Bool) (x : OpeningPair Bool Unit) : ¬ Binding commitment u x := by
  rintro ⟨ne,eq⟩
  apply ne
  exact (decode u x.1.1).symm.trans
    ((congrArg (flip u) eq).trans (decode u x.2.1))

theorem visible (b : Bool) :
    Commitment.exposed commitment.setup (fun a => commitment.apply a b <$> commitment.coins a) =
      (fun a => (a,flip a b)) <$> ($ᵗ Bool) := by
  simp only [commitment,Commitment.exposed,map_eq_bind_pure_comp,
    Function.comp_def,pure_bind]

theorem gap :
    distance
      (Commitment.exposed commitment.setup (fun u => commitment.apply u false <$> commitment.coins u))
      (Commitment.exposed commitment.setup (fun u => commitment.apply u true <$> commitment.coins u)) = 1 := by
  rw [visible,visible]
  let : MeasurableSpace (Bool × Bool) := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h := prEvent_le_prEvent_add_measureETVDist
    ((fun a => (a,flip a false)) <$> ($ᵗ Bool))
    ((fun a => (a,flip a true)) <$> ($ᵗ Bool))
    (fun z => z.1 = z.2) Measurable.of_discrete
  rw [prEvent_map,prEvent_map] at h
  simp only [flip,Bool.false_eq_true,ite_false,ite_true] at h
  simp at h
  exact h

def allPrograms (X W : Type) : Rules Bool Unit X Unit W where
  prover _ _ := True
  reader _ _ _ := True

/-- A proof that is empty because a valid witness is publicly
recoverable. The verifier checks the recovered witness. -/
def trivialProof {X W : Type} (R : Bool → X → W → Prop) (read : Bool → X → W) :
    Algorithms Bool Unit X Unit W where
  setup := pure ()
  check u _ x _ := R u x (read u x)
  prove _ _ _ _ := pure ()
  simulated := pure ()
  simulate _ _ _ := pure ()

theorem laws {X W : Type} (R : Bool → X → W → Prop) (read : Bool → X → W)
    (extract : ∀ u x w, R u x w → R u x (read u x)) :
    Laws ((trivialProof R read).forRelation R) (allPrograms X W) 0 0 := by
  refine ⟨?_,?_,?_⟩
  · intro u x w h
    apply (prEvent_eq_one_iff _ _).mpr
    exact fun _ _ => extract u x w h
  · intro T p _
    let r : Individual.Extractor Unit Unit T W := fun _ h t =>
      let v := (p.choose () h t).1
      pure (some (read v.1 v.2))
    refine ⟨r,trivial,le_of_eq ?_⟩
    apply (prEvent_eq_zero_iff _ _).mpr
    intro z hz h
    simp only [Individual.Task.trial,r,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨⟨⟩,_,u,_,t,_,_,rfl,rfl⟩ := hz
    exact h.2 ⟨_,rfl,h.1⟩
  · intro u x w _
    exact (distance_self _).le

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample
