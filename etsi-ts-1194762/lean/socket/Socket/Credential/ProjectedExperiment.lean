-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectedAssembly
import Socket.Credential.IndependentCompleteness

/-! # Projecting a common prover into local knowledge experiments

The input tape includes the public parameters of the other components
and the prover's retained coins. The setup sampler receives the public
Pedersen generators. Neither local extractor receives any other setup
coins, the issuer scoring key, an issuance log or another extractor's
output. Every component is evaluated on one retained presentation.

Local knowledge hypotheses must hold for these projections with their
auxiliary public input. This is a conditional composition rule. It does
not convert a proof that changes the original or uses a secret setup
trapdoor into a proof for these projected experiments. -/
namespace Socket.Credential

open OracleComp OracleSpec ENNReal Independent

variable {F G Msg Out Tape : Type} {L P : ℕ} {I : Scheme F L}

/-- All parameters other than the two sampled generators are fixed in
the frame or encoded in the statements of the retained output. -/
def Frame.withGenerators (X : Frame I G Msg Out P) (pg : PedGens G) : Frame I G Msg Out P :=
  {X with pg := pg}

structure Projections (X : Frame I G Msg Out P) (Tape : Type) where
  setup : PedGens G → ProbComp (I.Key × Tape)
  prove : PedGens G → I.Public → Tape → Out
  exterior : PedGens G → I.Public → Out → Prop
  coreCheck : PedGens G → I.Public → Out → Prop
  pluginCheck : (p : Fin P) → PedGens G → I.Public → Out → Prop
  core : PedGens G → I.Public → Tape → Out → ProbComp I.Result
  plugin : (p : Fin P) → PedGens G → I.Public → Tape → Out → ProbComp (X.meaning p).Result

namespace Projections
variable {X : Frame I G Msg Out P} (D : Projections X Tape)

local notation "Base" => PedGens G × I.Key × Tape × Out
local notation "Joint" => (PedGens G × I.Key × Tape × Out) × I.Result × X.Results

/-- A public prover runs once. Its coins are supplied by the common tape. -/
def originalAt (pg : PedGens G) : ProbComp Base :=
  (fun t => (pg,t.1,t.2,D.prove pg (I.pk t.1) t.2)) <$> D.setup pg

def readCore (z : Base) : ProbComp I.Result :=
  D.core z.1 (I.pk z.2.1) z.2.2.1 z.2.2.2

def readPlugin (z : Base) (p : Fin P) : ProbComp (X.meaning p).Result :=
  D.plugin p z.1 (I.pk z.2.1) z.2.2.1 z.2.2.2

def extractAt (z : Base) : ProbComp Joint := do
  let c ← D.readCore z
  let r ← packages (D.readPlugin z)
  pure (z,c,r)

variable (setupG : ProbComp (PedGens G))

def original : ProbComp Base := setupG >>= D.originalAt

def joint : ProbComp Joint := D.original setupG >>= D.extractAt

def coreTrial := D.original setupG >>= fun z => Prod.mk z <$> D.readCore z

def pluginTrial (p : Fin P) := D.original setupG >>= fun z => Prod.mk z <$> D.readPlugin z p

theorem original_law : Prod.fst <$> D.joint setupG =ᵈ D.original setupG := by
  unfold joint
  rw [map_bind]
  refine EvalDistEq.trans (my := D.original setupG >>= pure) ?_ (by simp)
  apply EvalDistEq.bind_right
  intro z
  simp only [extractAt,map_bind,map_pure]
  exact (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _)

theorem core_law : (fun y => (y.1,y.2.1)) <$> D.joint setupG =ᵈ D.coreTrial setupG := by
  unfold joint coreTrial
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  simp only [extractAt,map_bind,map_pure]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ (fun _ => EvalDistEq.bind_const _ _)

theorem plugin_law (p : Fin P) :
    (fun y => (y.1,y.2.2 p)) <$> D.joint setupG =ᵈ D.pluginTrial setupG p := by
  unfold joint pluginTrial
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  simp only [extractAt,map_bind,map_pure]
  refine (EvalDistEq.bind_const _ _).trans ?_
  have h := (packages_marginal (D.readPlugin z) p).map (Prod.mk z)
  rw [Functor.map_map] at h
  simpa only [map_eq_bind_pure_comp,Function.comp_def] using h

/-- The order of quantifiers is common activity first, then all the
local checks on that output. No replay gets to change this output. -/
def Accepted (z : Base) : Prop :=
  D.exterior z.1 (I.pk z.2.1) z.2.2.2 ∧ D.coreCheck z.1 (I.pk z.2.1) z.2.2.2 ∧
  ∀ p, D.pluginCheck p z.1 (I.pk z.2.1) z.2.2.2

variable [Field F] [AddCommGroup G] [Module F G]

def CoreMiss (z : Base) (e : I.Result) : Prop :=
  D.coreCheck z.1 (I.pk z.2.1) z.2.2.2 ∧ ¬ (X.withGenerators z.1).CoreWitness z.2.1 z.2.2.2 e

def PluginMiss (p : Fin P) (z : Base) (r : (X.meaning p).Result) : Prop :=
  D.pluginCheck p z.1 (I.pk z.2.1) z.2.2.2 ∧ ¬ (X.withGenerators z.1).PluginWitness p z.2.2.2 r

variable [DecidableEq F] [DecidableEq G]

/-- Simulate the remaining setup given only the binding challenger's
public parameters, then compare actual opening pairs. -/
def bindingClient (pg : PedGens G) : ProbComp (Option ((F × F) × (F × F))) := do
  let z ← D.originalAt pg
  let y ← D.extractAt z
  pure ((X.withGenerators pg).bindingReport z.2.2.2 y.2.1 y.2.2)

noncomputable def bindingAdvantage : ℝ≥0∞ :=
  Pr{let z ← (setupG >>= fun pg => Prod.mk pg <$> D.bindingClient pg)}[Frame.BindingSuccess z.1 z.2]

theorem binding_law :
    (fun y => (y.1.1,(X.withGenerators y.1.1).bindingReport y.1.2.2.2 y.2.1 y.2.2)) <$>
      D.joint setupG = (setupG >>= fun pg => Prod.mk pg <$> D.bindingClient pg) := by
  simp only [joint,original,bindingClient,originalAt,bind_assoc,bind_map_left,map_bind,
    extractAt,map_pure,pure_bind]

/-- Local extraction bounds use precisely the projected public inputs
of this prover, including the other modules' public parameters. No
simultaneous-success assumption or independence of failure events.
The issuer's scoring key occurs in the experiment only. -/
theorem projectedKnowledge
    (R : ∀ pg, (X.withGenerators pg).PublicRelation)
    (registered : ∀ z ∈ support (D.original setupG), D.exterior z.1 (I.pk z.2.1) z.2.2.2 →
      z.1.Y1 ≠ 0 ∧ (X.withGenerators z.1).PublicLayout (R z.1) z.2.1 z.2.2.2)
    (ε : ℝ≥0∞) (δ : Fin P → ℝ≥0∞)
    (coreSound : Pr{let z ← D.coreTrial setupG}[D.CoreMiss z.1 z.2] ≤ ε)
    (pluginSound : ∀ p, Pr{let z ← D.pluginTrial setupG p}[D.PluginMiss p z.1 z.2] ≤ δ p) :
    (Prod.fst <$> D.joint setupG =ᵈ D.original setupG) ∧
      Pr{let z ← D.joint setupG}[D.Accepted z.1 ∧
        ¬ (X.withGenerators z.1.1).ExplainsPublicly (R z.1.1) z.1.2.2.2 z.2.1 z.2.2] ≤
      ε + (∑ p, δ p) + D.bindingAdvantage setupG := by
  refine ⟨D.original_law setupG,?_⟩
  unfold bindingAdvantage
  rw [← D.binding_law setupG,prEvent_map]
  rw [← (D.core_law setupG).prEvent_eq,prEvent_map] at coreSound
  have localFail :
      Pr{let z ← D.joint setupG}[∃ p, D.PluginMiss p z.1 (z.2.2 p)] ≤ ∑ p, δ p := by
    refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have one := pluginSound p
    rwa [← (D.plugin_law setupG p).prEvent_eq,prEvent_map] at one
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le _ _ _).trans
      (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add coreSound localFail)) le_rfl))
  rintro ⟨z,e,r⟩ h ⟨⟨ext,ok,checks⟩,miss⟩
  change (D.CoreMiss z e ∨ ∃ p, D.PluginMiss p z (r p)) ∨ _
  by_cases core : (X.withGenerators z.1).CoreWitness z.2.1 z.2.2.2 e
  · by_cases all : ∀ p, (X.withGenerators z.1).PluginWitness p z.2.2.2 (r p)
    · rw [joint,mem_support_bind_iff] at h
      obtain ⟨z',hz',reached⟩ := h
      simp only [extractAt,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at reached
      obtain ⟨_,_,_,_,eq,_⟩ := reached
      subst z'
      obtain ⟨nonzero,layout⟩ := registered z hz' ext
      exact Or.inr (((X.withGenerators z.1).projectedAssembly _ _ _ e r layout nonzero core all).resolve_left miss)
    · push Not at all
      obtain ⟨p,hp⟩ := all
      exact Or.inl (Or.inr ⟨p,checks p,hp⟩)
  · exact Or.inl (Or.inl ⟨ok,core⟩)

end Projections
end Socket.Credential
