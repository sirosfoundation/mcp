-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentProduct

/-! # Statistical simulation with one shared commitment vector

The local packages below are independent once the public setting,
committed vector, opening coins and witnesses are fixed. Every package
uses its own local randomness, including any independently generated
parameters. All other public data are fixed. In particular this lemma
alone gives no simulation of correlated random-oracle programs.

The intended first component is committed disclosure and the others
are additional relations on subsets, as in Vision, §3.1 and Figure 1.
Their local views can overlap and have different arities and types. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal MeasureTheory

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N n : ℕ}

def commitments (pg : PedGens G) (m r : Fin N → F) : Fin N → G :=
  fun i => m i • pg.Y0 + r i • pg.Y1

/-- This uses only surjectivity of the blinding map. The translation
is in the proof of equality of laws, never an input to the simulator. -/
theorem shared_hiding [SampleableType F] (pg : PedGens G)
    (onto : Function.Surjective fun a : F => a • pg.Y1) (m : Fin N → F) :
    commitments pg m <$> ($ᵗ (Fin N → F) : ProbComp _) =ᵈ
    commitments pg (0 : Fin N → F) <$> ($ᵗ (Fin N → F) : ProbComp _) := by
  choose t ht using fun i => onto (m i • pg.Y0)
  change ∀ i, t i • pg.Y1 = m i • pg.Y0 at ht
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.addLeft t).bijective).map (commitments pg (0 : Fin N → F))
  have eq : (fun r => commitments pg (0 : Fin N → F) ((Equiv.addLeft t) r)) = commitments pg m := by
    funext r i
    change 0 • pg.Y0 + (t i + r i) • pg.Y1 = m i • pg.Y0 + r i • pg.Y1
    rw [zero_smul,zero_add,add_smul,ht]
  rwa [Functor.map_map,eq] at law

/-- A public layout and a common test on the sampled commitments.
For example, the gate can exclude identity commitments. -/
structure Layout (G : Type) (N n : ℕ) where
  width : Fin n → ℕ
  select : (i : Fin n) → Fin (width i) → Fin N
  gate : (Fin N → G) → Bool

namespace Layout
variable (X : Layout G N n) {Y W : Fin n → Type}

abbrev Transcript (G : Type) (N : ℕ) (Y : Fin n → Type) :=
  (Fin N → G) × Option ((i : Fin n) → Y i)

abbrev Honest (F : Type) (W Y : Fin n → Type) :=
  (i : Fin n) → (Fin (X.width i) → G) → (Fin (X.width i) → F × F) → W i → ProbComp (Y i)

abbrev Sim (Y : Fin n → Type) :=
  (i : Fin n) → (Fin (X.width i) → G) → ProbComp (Y i)

def realPackages (real : X.Honest F W Y) (m r : Fin N → F) (w : ∀ i, W i)
    (C : Fin N → G) (i : Fin n) :=
  real i (C ∘ X.select i) (fun j => (m (X.select i j), r (X.select i j))) (w i)

def simPackages (sim : X.Sim Y) (C : Fin N → G) (i : Fin n) :=
  sim i (C ∘ X.select i)

/-- Retain even the commitments on the abort branch. A presentation
that erases these commitments on abort is a postprocessing. -/
def release (C : Fin N → G) (k : ∀ i, ProbComp (Y i)) : ProbComp (Transcript G N Y) :=
  if X.gate C then (fun y => (C, some y)) <$> packages k else pure (C, none)

variable [SampleableType F] (pg : PedGens G)

/-- All components are supplied projections of the same sampled tape. -/
def present (real : X.Honest F W Y) (m : Fin N → F) (w : ∀ i, W i) :
    ProbComp (Transcript G N Y) := do
  let r ← $ᵗ (Fin N → F)
  let C := commitments pg m r
  X.release C (X.realPackages real m r w C)

/-- The only inputs after public setup are the local simulators.
The replacement vector consists entirely of zero messages. -/
def simulate (sim : X.Sim Y) : ProbComp (Transcript G N Y) := do
  let r ← $ᵗ (Fin N → F)
  let C := commitments pg (0 : Fin N → F) r
  X.release C (X.simPackages sim C)

def Close (real : X.Honest F W Y) (sim : X.Sim Y)
    (m : Fin N → F) (w : ∀ i, W i) (ε : Fin n → ℝ≥0∞) : Prop :=
  ∀ r, let C := commitments pg m r
       X.gate C = true → ∀ i,
       distance (X.realPackages real m r w C i) (X.simPackages sim C i) ≤ ε i

/-- A single public simulator works for each admissible witness family
satisfying the local bounds. The gate is identical in both games. -/
theorem statisticalSimulation (onto : Function.Surjective fun a : F => a • pg.Y1)
    (real : X.Honest F W Y) (sim : X.Sim Y) (m : Fin N → F) (w : ∀ i, W i)
    (ε : Fin n → ℝ≥0∞) (localBounds : X.Close pg real sim m w ε) :
    distance (X.present pg real m w) (X.simulate (F := F) pg sim) ≤ ∑ i, ε i := by
  let : MeasurableSpace (Transcript G N Y) := ⊤
  have law := (shared_hiding pg onto m).bind_left fun C => X.release C (X.simPackages sim C)
  rw [bind_map_left,bind_map_left] at law
  refine (measureETVDist_congr EvalDistEq.rfl law.symm).trans_le ?_
  unfold present
  refine (distance_bind _ _ _ _ (distance_self _).le ?_).trans_eq (zero_add _)
  intro r
  dsimp only [release]
  split
  next ok => exact (distance_map _ _ _).trans (packages_distance _ _ ε (localBounds r ok))
  next => rw [distance_self]; exact zero_le

/-- Fix the public setting and choose all simulators before the private
input is quantified. The real witness may include hidden, uncommitted
attributes, a signature and the auxiliary input of every module. -/
theorem uniformSimulation (onto : Function.Surjective fun a : F => a • pg.Y1)
    (real : X.Honest F W Y) (ε : Fin n → ℝ≥0∞)
    (admit : (Fin N → F) → (∀ i, W i) → Prop)
    (localSim : ∀ i, ∃ sim : (Fin (X.width i) → G) → ProbComp (Y i),
      ∀ m w, admit m w → ∀ r, let C := commitments pg m r
                              X.gate C = true →
                              distance (X.realPackages real m r w C i) (sim (C ∘ X.select i)) ≤ ε i) :
    ∃ sim : X.Sim Y, ∀ m w, admit m w →
      distance (X.present pg real m w) (X.simulate (F := F) pg sim) ≤ ∑ i, ε i := by
  choose sim localLaw using localSim
  refine ⟨sim, fun m w h => X.statisticalSimulation pg onto real sim m w ε ?_⟩
  exact fun r ok i => localLaw i m w h r ok

/-- Two eligible witnesses for the same public setting and local
simulators. The gate can expose its abort without another loss. -/
theorem twoWitness (onto : Function.Surjective fun a : F => a • pg.Y1)
    (real : X.Honest F W Y) (sim : X.Sim Y) (m m' : Fin N → F) (w w' : ∀ i, W i)
    (ε ε' : Fin n → ℝ≥0∞) (left : X.Close pg real sim m w ε) (right : X.Close pg real sim m' w' ε') :
    distance (X.present pg real m w) (X.present pg real m' w') ≤ (∑ i, ε i) + ∑ i, ε' i := by
  let : MeasurableSpace (Transcript G N Y) := ⊤
  refine (measureETVDist_triangle _ (X.simulate (F := F) pg sim) _).trans
    (add_le_add (X.statisticalSimulation pg onto real sim m w ε left) ?_)
  rw [measureETVDist_comm]
  exact X.statisticalSimulation pg onto real sim m' w' ε' right

end Layout
end Socket.Credential.Independent
