-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SingleChallengeKnowledge
import Socket.Credential.PublicHiding

/-! # Installing a local proof system once for all three guarantees

The individual relation, setup and verification rule are shared by
honest proving, simulation and extraction. Index zero is committed
disclosure. The other systems obtain the openings at their ordered
subsets. Only the public part of a statement reaches the simulator. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)

structure SystemProof {U S X Y W : Type} (f : Individual.Task U S X Y W) where
  setup : ProbComp S
  independent : ∀ u, f.setup u =ᵈ setup
  prove : S → U → X → W → ProbComp Y
  simulated : ProbComp S
  simulate : S → U → X → ProbComp Y

namespace SystemProof

variable {U S X Y W : Type} {f : Individual.Task U S X Y W}
    (l : SystemProof f)

def honest (u : U) (x : X) (w : W) := packet l.setup (fun a => l.prove a u x w)
def fake (u : U) (x : X) := packet l.simulated (fun a => l.simulate a u x)

def Complete : Prop := ∀ u x w, f.relation u x w →
  Pr{let z ← l.honest u x w}[f.check u z.1 x z.2] = 1

def Failure (ε : ℝ≥0∞) : Prop := ∀ u x w, f.relation u x w →
  Pr{let z ← l.honest u x w}[¬ f.check u z.1 x z.2] ≤ ε

def Private (δ : ℝ≥0∞) : Prop := ∀ u x w, f.relation u x w →
  distance (l.honest u x w) (l.fake u x) ≤ δ

end SystemProof

/-- All four directions of the interface. Map real witnesses into
the module, read its answers back, agree on the verifier, and use
the same honest prover on every relevant true statement. -/
structure Installed (i : Fin (P+1)) {X W : Type}
    (f : Individual.Task U (S i) X (Y i) W) extends Adapter m c i f where
  proof : SystemProof f
  encode : ∀ x, Evidence (m.request x) R i → W
  valid : ∀ u x pk v t, Local (m.request x) c u pk i v t.1 t.2 →
    f.relation u (toAdapter.statement x pk v) (encode x t)
  backwards : ∀ u h x pk v y, f.check u h (toAdapter.statement x pk v) y →
    checks (m.request x) (m.system x) u pk i h v y
  prove : ∀ u h x pk v t, Local (m.request x) c u pk i v t.1 t.2 →
    (m.system x).prove u pk i h ((m.request x).publicInput i v) t.1 t.2 =ᵈ
      proof.prove h u (toAdapter.statement x pk v) (encode x t)

variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (d : ∀ i, Installed m c i (f i))

def simulation (x : I) : Simulator (U := U) (G := G) (m.request x) S Y where
  params _ i := (d i).proof.simulated
  prove u pk i h input := (d i).proof.simulate h u ((d i).statement x pk input.1.2)

theorem real_law (x : I) (pk : PK) (u : U) (v : Fin N → G) (i : Fin (P+1))
    (t : Evidence (m.request x) R i)
    (ok : Local (m.request x) c u pk i v t.1 t.2) :
    localReal (m.request x) (m.system x) u pk i v t.1 t.2 =ᵈ
      (d i).proof.honest u ((d i).statement x pk v) ((d i).encode x t) := by
  simp only [localReal,SystemProof.honest,packet,m.same,← (d i).params]
  exact EvalDistEq.bind ((d i).proof.independent u) (fun h => ((d i).prove u h x pk v t ok).map _)

theorem sim_law (x : I) (pk : PK) (u : U) (v : Fin N → G) (i : Fin (P+1)) :
    localSim (m.request x) (simulation m c d x) u pk i v =
      (d i).proof.fake u ((d i).statement x pk v) := rfl


theorem matched (x : I) (pk : PK) (u : U) (v : Fin N → G) (i : Fin (P+1))
    (h : S i) (y : Y i) :
    checks (m.request x) (m.system x) u pk i h v y ↔
      (f i).check u h ((d i).statement x pk v) y :=
  ⟨(d i).accept _ _ _ _ _ _,(d i).backwards _ _ _ _ _ _⟩

theorem individualPerfect (h : ∀ i, (d i).proof.Complete) (x : I) (pk : PK) (u : U) :
    Perfect (m.request x) c (m.system x) u pk := by
  intro i v op w ok
  have H := h i _ _ _ ((d i).valid u x pk v (op,w) ok)
  rw [(real_law m c d x pk u v i (op,w) ok).prEvent_eq]
  simp only [matched m c d x pk u v i]
  exact H

theorem individualFailure (ε : Fin (P+1) → ℝ≥0∞)
    (h : ∀ i, (d i).proof.Failure (ε i)) (x : I) (pk : PK) (u : U) :
    LocalCompleteness (m.request x) c (m.system x) u pk ε := by
  intro i v op w ok
  have H := h i _ _ _ ((d i).valid u x pk v (op,w) ok)
  rw [(real_law m c d x pk u v i (op,w) ok).prEvent_eq]
  simp only [matched m c d x pk u v i]
  exact H

theorem individualPrivate (δ : Fin (P+1) → ℝ≥0∞)
    (h : ∀ i, (d i).proof.Private (δ i)) (x : I) (pk : PK) (u : U) :
    LocalPrivacy (m.request x) c (m.system x) (simulation m c d x) u pk δ := by
  let : ∀ i, MeasurableSpace (Pack S Y i) := fun _ => ⊤
  intro i v op w ok
  have H := h i _ _ _ ((d i).valid u x pk v (op,w) ok)
  rw [sim_law m c d x pk u v i]
  exact (measureETVDist_congr (real_law m c d x pk u v i (op,w) ok) EvalDistEq.rfl).trans_le H

end Socket.Credential.Disclosure.Abstract.Selected.Side
