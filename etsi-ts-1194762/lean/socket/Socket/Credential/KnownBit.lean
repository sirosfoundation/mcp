-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRepresentatives
import Socket.Credential.MarginalSeparation

/-! # A predicate that fixes a committed value in public

Two signed positions, one commitment. The predicate requires
the selected bit to equal a public input bit. At a fixed request,
records can differ elsewhere. Commitments perfectly reveal the
selected value given the public setup. Authentication is a toy
relation. The test only distinguishes privacy requirements. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.KnownBit

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open MarginalExample
attribute [local instance] Description.msgEq Point.msgEq

abbrev CoreInput := CoreStatement Bool Bool Unit Unit 2 1
abbrev Extra := PredicateStatement Bool Unit Bool 2 1 1

def authentication (_ : Unit) (_ : Fin 2 → Bool) (_ : Unit) : Prop := True

def predicateRule (_ : Fin 1) (_ : Fin 1 → Fin 2) (value : Bool)
    (xs : List Bool) (_ : Unit) : Prop := xs = [value]

def coreRead (u : Bool) (x : CoreInput) : AuthWitness Bool Unit Unit 2 1 :=
  (fun i => if i = x.committed 0 then flip u (x.context.2 0)
     else decide ((i,true) ∈ x.disclosed),(),fun _ => ())

def readExtra (u : Bool) (x : Extra) : EvidenceAt Bool Unit Unit 1 :=
  (fun j => (flip u (x.selected j),()),())

def coreAlg :=
  trivialProof (credential commitment authentication) coreRead

def extraAlg (j : Fin 1) :=
  trivialProof (predicate (L := 2) (N := 1) (Context := Unit) (width := fun _ => 1)
    (Public := fun _ => Bool) (Aux := fun _ => Unit) commitment predicateRule j)
    readExtra

def desc : Description where
  F := Bool
  R := Unit
  U := Bool
  G := Bool
  PK := Unit
  A := Unit
  Context := Unit
  L := 2
  N := 1
  P := 1
  width _ := 1
  Public _ := Bool
  Aux _ := Unit
  S₀ := Unit
  Y₀ := Unit
  S _ := Unit
  Y _ := Unit
  c := commitment
  dummy := false
  verify := authentication
  phi := predicateRule
  core := coreAlg
  plugins := extraAlg

theorem core_laws :
    Laws (coreSystem commitment authentication coreAlg)
      (allPrograms CoreInput (AuthWitness Bool Unit Unit 2 1)) 0 0 := by
  refine laws (credential commitment authentication) coreRead ?_
  intro u x w h
  have E : flip u (x.context.2 0) = w.1 (x.committed 0) := by
    rw [h.2.2 0]
    exact decode _ _
  refine ⟨trivial,?_,?_⟩
  · rintro ⟨i,b⟩ hi
    have read : w.1 i = b := h.2.1 (i,b) hi
    change (if i = x.committed 0 then flip u (x.context.2 0)
      else decide ((i,true) ∈ x.disclosed)) = b
    split
    next eq => rw [E,← eq,read]
    next =>
      cases b
      · apply decide_eq_false
        intro bad
        have both : w.1 i = true := h.2.1 (i,true) bad
        rw [read] at both
        contradiction
      · exact decide_eq_true hi
  · intro j
    rw [Subsingleton.elim j 0]
    simpa only [coreRead,ite_true,E] using h.2.2 0

theorem extra_laws (j : Fin 1) :
    Laws (pluginSystems desc.c desc.phi desc.plugins j)
      (allPrograms Extra (EvidenceAt Bool Unit Unit 1)) 0 0 := by
  refine laws (predicate desc.c desc.phi j) readExtra ?_
  intro u x w h
  have E : readExtra u x = w := by
    refine Prod.ext (funext fun i => Prod.ext ?_ (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
    change flip u (x.selected i) = (w.1 i).1
    rw [h.1 i]
    exact decode _ _
  rw [E]
  exact h

def pick : PublicSampler.Select desc := fun z _ _ => z.input (0 : Fin 1)

theorem selected (z : Issue.Stmt desc) (key : desc.PK) (w : Visible.Witness desc)
    (ok : desc.task.relation () (z,key) w) (i : Fin desc.N) :
    w.1 (z.committed i) = z.input (0 : Fin 1) := by
  have H := ok.2.2 (0 : Fin 1)
  change List.ofFn (fun j : Fin 1 => w.1 (z.committed (z.pick (0 : Fin 1) j))) = [z.input (0 : Fin 1)] at H
  have eq : z.pick (0 : Fin 1) (0 : Fin 1) = i := @Subsingleton.elim (Fin 1) _ _ _
  rw [List.ofFn_succ] at H
  have E := (List.cons.inj H).1
  rw [← eq]
  exact E

theorem possible : PublicSampler.Possible desc pick :=
  fun z pk w ok j => ⟨w,ok,selected z pk w ok j⟩

theorem sameQuestion : RealPair.PairHiding desc 0 := by
  intro t j
  unfold RealPair.slot RealPair.position
  rw [selected _ _ _ (t.ok false),selected _ _ _ (t.ok true),distance_self]


theorem privateRoles (i : desc.point.Index) : (desc.point.methods i).proof.Private 0 := by
  change Fin (1+1) at i
  cases i using Fin.cases with
  | zero => exact core_laws.privateView
  | succ j => exact (extra_laws j).privateView

theorem publicSimulation :
    (PublicSampler.protocol desc (PublicSampler.sampled desc pick)).Private 0 := by
  have H := PublicSampler.simulate desc pick possible 0 sameQuestion
    (fun _ => 0) privateRoles
  rwa [Finset.sum_const_zero,mul_zero,add_zero] at H

def requestBit (published : Bool) : Issue.Stmt desc where
  context := ()
  disclosed := []
  committed _ := (0 : Fin 2)
  pick _ := id
  input _ := published
  unique := fun a b _ => @Subsingleton.elim (Fin 1) _ a b
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_id

def input (published secret : Bool) : Visible.Witness desc :=
  ((fun i : Fin 2 => if i = (0 : Fin 2) then published else secret),(),fun _ => ())

theorem valid (published secret : Bool) :
    desc.task.relation () (requestBit published,()) (input published secret) := by
  refine ⟨trivial,?_,?_⟩
  · intro j h
    exact False.elim (List.not_mem_nil h)
  · intro j
    rfl

theorem distinctRecords (published : Bool) :
    (input published false).1 ≠ (input published true).1 :=
  fun h => Bool.false_ne_true (congrFun h (1 : Fin 2))

theorem dummyFailure (secret : Bool) :
    distance (desc.protocol.honest () (requestBit true,()) (input true secret))
      (desc.protocol.fake () (requestBit true,())) = 1 := by
  let : MeasurableSpace (Visible.Full desc) := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  let : MeasurableSpace (desc.U × desc.G) := ⊤
  have lo := distance_map (Visible.see desc (0 : Fin 1))
    (desc.protocol.honest () (requestBit true,()) (input true secret))
    (desc.protocol.fake () (requestBit true,()))
  have H := (measureETVDist_congr
    (Visible.real desc (requestBit true) () (input true secret) (0 : Fin 1)).symm
    (Visible.fake desc (requestBit true) () (0 : Fin 1)).symm).trans_le lo
  rw [measureETVDist_comm] at H
  exact gap.symm.trans_le H

theorem sameHistory {S : Type} (play : Collusion.Play desc S) (start : Issue.Params desc → S) :
    Collusion.experiment desc play start false =ᵈ Collusion.experiment desc play start true :=
  RealPair.linked desc play start privateRoles sameQuestion

def allJoint :
    Individual.Admissible Unit (Issue.Params desc) (Issue.Stmt desc × desc.PK)
      (Issue.Output desc) (Visible.Witness desc) where
  prover _ _ := True
  reader _ _ _ := True

local notation "sys" => (system desc.c desc.verify desc.phi desc.core desc.plugins)
local notation "ports" => (links desc.c desc.verify desc.phi desc.core desc.plugins)
local notation "internalForm" => (internal desc.c desc.verify desc.phi desc.core desc.plugins allJoint)

def rules : Issue.PrefixView.RulesAt desc := fun _ =>
  { prover := fun _ _ => True
    reader := fun _ _ _ => True }

theorem strong_binding : Composite.Secure desc.c (fun _ => True) 0 := by
  intro r _
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  rintro z _ ⟨a,_,h⟩
  exact MarginalExample.binding z.1 a h

theorem correct : desc.protocol.Complete := by
  refine perfect desc.c desc.verify desc.phi desc.core desc.plugins desc.dummy ?_
  refine Composite.complete sys desc.c ports desc.dummy ?_
  intro j
  cases j using Fin.cases with
  | zero => exact core_laws.complete
  | succ j => exact (extra_laws j).complete

theorem knowledge : desc.task.Knowledge (pure ()) allJoint 0 := by
  have H := Composite.knowledge sys desc.c ports rules internalForm 0 (fun _ => 0)
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
    strong_binding
  have K : Composite.LocalGames sys desc.c ports rules (fun _ => 0) := by
    intro j
    cases j using Fin.cases with
    | zero => exact core_laws.knowledge
    | succ j => exact (extra_laws j).knowledge
  have R := H K
  simp only [Finset.sum_const_zero,add_zero] at R
  exact extract desc.c desc.verify desc.phi desc.core desc.plugins allJoint 0 R

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.KnownBit
