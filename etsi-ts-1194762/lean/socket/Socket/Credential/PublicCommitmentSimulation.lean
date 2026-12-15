-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.StatisticalSetup

/-! # Public simulation of the commitment portion

The simulator has two stages with no private setup state between
them. The first stage can depend on the public system. Only the
second stage sees the input. This permits message choices that
depend on the public request. -/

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

variable (dummy : F) (x : I) (pk : PK) (w : (m.request x).Witness)

/-- First sample public parameters. After receiving the public
request and issuer key, generate the vector of commitments. -/
structure Front (U I PK G : Type) (N : ℕ) where
  setup : ProbComp U
  generate : U → I → PK → ProbComp (Fin N → G)

def Front.output (g : Front U I PK G N) (x : I) (pk : PK) :
    ProbComp (U × (Fin N → G)) :=
  Commitment.exposed g.setup (fun u => g.generate u x pk)

variable (g : Front U I PK G N)

/-- Use the same verifier, honest setup and honest prover. All
local simulated parameters are prepared before the request. -/
def assemble : SystemProof (task m c) :=
  { protocol m c d dummy with
    simulated := do
      let u ← g.setup
      Prod.mk u <$> packages (fun i => (d i).proof.simulated)
    simulate := fun p _ x => do
      let v ← g.generate p.1 x.1 x.2
      let y ← packages (fun i =>
        (simulation m c d x.1).prove p.1 x.2 i (p.2 i) ((m.request x.1).publicInput i v))
      pure (v,y) }

def front (v : (U × Parameters S) × (Fin N → G) × Parameters Y) := (v.1.1,v.2.1)

def finish (z : U × (Fin N → G)) : ProbComp ((U × Parameters S) × (Fin N → G) × Parameters Y) :=
  publish <$> finishSimulation (m.request x) (simulation m c d x) pk z

theorem finishLaw :
    (assemble m c d dummy g).fake () (x,pk) =ᵈ (g.output x pk >>= finish m c d x pk) := by
  let sim := simulation m c d x
  let weights := fun u => twoStage (sim.params u) (g.generate u x pk) id
    (fun v i a => sim.prove u pk i a ((m.request x).publicInput i v))
  have A : (assemble m c d dummy g).fake () (x,pk) =
      publish <$> Commitment.exposed g.setup weights := by
    simp only [SystemProof.fake,assemble,packet,Commitment.exposed,weights,
      twoStage,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
    rfl
  rw [A]
  simp only [Front.output,Commitment.exposed,bind_assoc,bind_map_left,map_bind]
  refine EvalDistEq.bind_right g.setup fun u => ?_
  have H := ((twoStage_law (sim.params u) (g.generate u x pk) id
    (fun v i a => sim.prove u pk i a ((m.request x).publicInput i v))).map (Prod.mk u)).map publish
  simp only [map_bind,id_eq,finish,finishSimulation,weights,sim] at H ⊢
  exact H

theorem readFinished (q : ProbComp (U × (Fin N → G))) :
    front <$> (q >>= finish m c d x pk) =ᵈ q := by
  have E : (q >>= pure) =ᵈ q := by rw [bind_pure]
  rw [map_bind]
  refine EvalDistEq.trans ?_ E
  refine EvalDistEq.bind_right _ fun z => ?_
  simp only [finish,finishSimulation,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,front,publish]
  exact EvalDistEq.bind_const _ _

theorem readHonest :
    front <$> (protocol m c d dummy).honest () (x,pk) ⟨x,w⟩ =ᵈ
      c.shownVector (w.messages ∘ (m.request x).committed) := by
  rw [real,Functor.map_map]
  exact shownReal (m.request x) c (m.system x) pk w

theorem nearFinish (ok : (m.request x).Valid pk w)
    (δ : Fin (P+1) → ℝ≥0∞) (loc : ∀ i, (d i).proof.Private (δ i)) :
    distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
      (c.shownVector (w.messages ∘ (m.request x).committed) >>= finish m c d x pk) ≤
        ∑ i, δ i := by
  rw [real]
  have H := (distance_map publish _ _).trans (sameCoins (m.request x) c (m.system x)
    (simulation m c d x) pk w δ (fun u _ => individualPrivate m c d δ loc x pk u) ok)
  rw [map_bind] at H
  exact H


/-- The extra local simulated parameters and proofs do not change
the distance between any two proposed public commitment laws. -/
theorem finishDistance (p q : ProbComp (U × (Fin N → G))) :
    distance (p >>= finish m c d x pk) (q >>= finish m c d x pk) =
      distance p q := by
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  refine le_antisymm (Session.postprocess _ _ _) ?_
  exact (measureETVDist_congr (readFinished m c d x pk p).symm
    (readFinished m c d x pk q).symm).trans_le (distance_map _ _ _)

noncomputable def frontLoss : ℝ≥0∞ :=
  distance (c.shownVector (w.messages ∘ (m.request x).committed)) (g.output x pk)

theorem frontLower :
    frontLoss m c x pk w g ≤
      distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
        ((assemble m c d dummy g).fake () (x,pk)) := by
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  have E := ((finishLaw m c d dummy x pk g).map front).trans
    (readFinished m c d x pk (g.output x pk))
  exact (measureETVDist_congr (readHonest m c d dummy x pk w).symm
    E.symm).trans_le (distance_map _ _ _)

theorem frontUpper (ok : (m.request x).Valid pk w)
    (δ : Fin (P+1) → ℝ≥0∞) (loc : ∀ i, (d i).proof.Private (δ i)) :
    distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
      ((assemble m c d dummy g).fake () (x,pk)) ≤ (∑ i, δ i) + frontLoss m c x pk w g := by
  let : MeasurableSpace ((U × Parameters S) × (Fin N → G) × Parameters Y) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl (finishLaw m c d dummy x pk g)).trans_le ?_
  exact (measureETVDist_triangle _
    (c.shownVector (w.messages ∘ (m.request x).committed) >>= finish m c d x pk) _).trans
    (add_le_add (nearFinish m c d dummy x pk w ok δ loc) (Session.postprocess _ _ _))

/-- The two real presentations may use distinct credentials. No
dummy message or hiding condition is needed in this comparison. -/
theorem compareReal (y : (m.request x).Witness) (ok : (m.request x).Valid pk w)
    (other : (m.request x).Valid pk y)
    (δ : Fin (P+1) → ℝ≥0∞) (loc : ∀ i, (d i).proof.Private (δ i)) :
    let V := fun t : (m.request x).Witness => c.shownVector (t.messages ∘ (m.request x).committed)
    let H := fun t : (m.request x).Witness => (protocol m c d dummy).honest () (x,pk) ⟨x,t⟩
    distance (V w) (V y) ≤ distance (H w) (H y) ∧
    distance (H w) (H y) ≤ (∑ i, δ i) + distance (V w) (V y) + (∑ i, δ i) := by
  intro V H
  let : MeasurableSpace ((U × Parameters S) × (Fin N → G) × Parameters Y) := ⊤
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  constructor
  · exact (measureETVDist_congr (readHonest m c d dummy x pk w).symm
      (readHonest m c d dummy x pk y).symm).trans_le (distance_map _ _ _)
  · refine (measureETVDist_triangle _ (V y >>= finish m c d x pk) _).trans (add_le_add ?_ ?_)
    · exact (measureETVDist_triangle _ (V w >>= finish m c d x pk) _).trans
        (add_le_add (nearFinish m c d dummy x pk w ok δ loc) (Session.postprocess _ _ _))
    · rw [measureETVDist_comm]
      exact nearFinish m c d dummy x pk y other δ loc

end Socket.Credential.Disclosure.Abstract.Selected.Side.Composite
