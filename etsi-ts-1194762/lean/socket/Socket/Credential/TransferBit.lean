-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MarginalCommitment
import Socket.Credential.TypedPrivacyReuse
import Socket.Credential.TypedStatisticalSetup

/-! # Honest coverage need not transfer whole knowledge

A public, perfectly binding one-bit commitment. The credential verifier
decodes it and checks authentication. The retained predicate requires a
set bit but its checker accepts the empty proof. The old authentication
rule enforces the predicate by itself. A replacement can change what
passes on an untrue input while preserving every true input's view.
This is a finite implication test with no signature hardness assumption. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.TransferBit

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open MarginalExample (commitment flip decode trivialProof laws allPrograms)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Rule := Bool → Bool → Prop
abbrev Input := CoreStatement Bool Bool Bool Bool 1 1
abbrev Cred := AuthWitness Bool Unit Unit 1 1

def required (_ : Bool) (x : Bool) : Prop := x = true
def indexed (pk x : Bool) : Prop := x = pk
def either (_ _ : Bool) : Prop := True

def authentication (q : Rule) (pk : Bool) (m : Fin 1 → Bool) (_ : Unit) : Prop :=
  q pk (m 0)

def decodeCore (u : Bool) (x : Input) : Cred :=
  (fun _ => flip u (x.context.2 0),(),fun _ => ())

def core (q : Rule) :=
  trivialProof (credential commitment (authentication q)) decodeCore

def profile (q : Rule) : Description where
  F := Bool
  R := Unit
  U := Bool
  G := Bool
  PK := Bool
  A := Unit
  Context := Bool
  L := 1
  N := 1
  P := 1
  width _ := 1
  Public _ := Unit
  Aux _ := Unit
  S₀ := Unit
  Y₀ := Unit
  S _ := Unit
  Y _ := Unit
  c := commitment
  dummy := true
  verify := authentication q
  phi _ _ _ xs _ := xs = [true]
  core := core q
  plugins _ := ⟨pure (),fun _ _ _ _ => True,fun _ _ _ _ => pure (),pure (),fun _ _ _ => pure ()⟩

abbrev old := profile required

def changeTo (q : Rule) : Exchange.Core old where
  PK := Bool
  A := Unit
  S := Unit
  Y := Unit
  verify := authentication q
  prove := core q

theorem installed (q : Rule) : Exchange.install old (changeTo q) = profile q := rfl

theorem coreLaws (q : Rule) :
    Laws (coreSystem commitment (authentication q) (core q))
      (allPrograms Input Cred) 0 0 := by
  refine laws (credential commitment (authentication q)) decodeCore ?_
  intro u x w h
  have E : decodeCore u x = w := by
    refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    change flip u (x.context.2 0) = w.1 i
    rw [h.2.2 0,Subsingleton.elim (x.committed 0) i]
    exact decode _ _
  rw [E]
  exact h

theorem binding : Composite.Secure old.c (fun _ => True) 0 := by
  intro r _
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  rintro z _ ⟨a,_,h⟩
  exact MarginalExample.binding z.1 a h

def item (nonce : Bool) : Issue.Stmt old where
  context := nonce
  disclosed := []
  committed := id
  pick _ := id
  input _ := ()
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_id

def values (x : Bool) : Issue.Values old := fun _ => x
def witness (x : Bool) : Visible.Witness old := (values x,(),fun _ => ())

/-- The selected coordinate is the entire vector. -/
theorem valid (q : Rule) (z : Issue.Stmt old) (pk : Bool) (w : Visible.Witness old) :
    (profile q).task.relation () (z,pk) w ↔
      q pk (w.1 (0 : Fin 1)) ∧ w.1 (0 : Fin 1) = true := by
  constructor
  · intro good
    have H := good.2.2 (0 : Fin 1)
    change List.ofFn (fun j : Fin 1 => w.1 (z.committed (z.pick (0 : Fin 1) j))) = [true] at H
    rw [List.ofFn_succ] at H
    have E := (List.cons.inj H).1
    erw [show z.committed (z.pick (0 : Fin 1) (0 : Fin 1)) = (0 : Fin 1) from
      @Subsingleton.elim (Fin 1) _ _ _] at E
    exact ⟨good.1,E⟩
  · rintro ⟨h,set⟩
    refine ⟨h,?_,?_⟩
    · intro a ha
      apply False.elim
      exact z.disjoint (List.mem_map.mpr ⟨a,ha,rfl⟩)
        (List.mem_ofFn.mpr ⟨(0 : Fin 1),@Subsingleton.elim (Fin 1) _ _ _⟩)
    · intro p
      change List.ofFn (fun j : Fin 1 => w.1 (z.committed (z.pick p j))) = [true]
      erw [List.ofFn_succ,List.ofFn_zero,show z.committed (z.pick p (0 : Fin 1)) = (0 : Fin 1) from
        @Subsingleton.elim (Fin 1) _ _ _,set]
      rfl

theorem covered (q : Rule) : Exchange.Shared.Transfer.Covered old (changeTo q) := by
  intro z pk w ok
  exact ⟨pk,w.1,w.2.1,((valid q z pk w).mp ok).2,ok.2.1,fun _ => rfl⟩

/-- Here even the full honest output, including the core slot, agrees. -/
theorem coveredView (q : Rule) (z : Issue.Stmt old) (pk : Bool) (w : Visible.Witness old)
    (ok : (profile q).task.relation () (z,pk) w) :
    old.task.relation () (z,pk) w ∧
    old.protocol.honest () (z,pk) w = (profile q).protocol.honest () (z,pk) w :=
  ⟨⟨((valid q z pk w).mp ok).2,ok.2⟩,rfl⟩

theorem complete (q : Rule) : (profile q).protocol.Complete := by
  let d := profile q
  refine perfect d.c d.verify d.phi d.core d.plugins d.dummy ?_
  refine Composite.complete (system d.c d.verify d.phi d.core d.plugins)
    d.c (links d.c d.verify d.phi d.core d.plugins) d.dummy ?_
  intro j
  cases j using Fin.cases with
  | zero => exact (coreLaws q).complete
  | succ j =>
    intro u x w _
    exact (prEvent_eq_one_iff _ _).mpr (fun _ _ => trivial)

/-- The dummy is true, as is every bit selected by a true input.
No hiding of two arbitrary messages under public parameters is used. -/
theorem oldPrivate : old.protocol.Private 0 := by
  have loc : ∀ i, (old.point.methods i).proof.Private 0 := by
    intro i
    change Fin (1+1) at i
    cases i using Fin.cases with
    | zero => exact (coreLaws required).privateView
    | succ j =>
      intro u x w _
      exact (distance_self _).le
  apply (Hiding.exact_local old 0 loc).mpr
  intro z pk w ok
  have E : w.1 ∘ z.committed = fun _ : Fin old.N => old.dummy := by
    funext j
    rw [Function.comp_apply,show z.committed j = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _]
    exact ((valid required z pk w).mp ok).2
  rw [Hiding.fee,E,distance_self]

theorem transferredPrivacy (q : Rule) : (profile q).protocol.Private 0 := by
  have H := Exchange.Shared.Transfer.byCoverage old (changeTo q) 0 0
    (coreLaws q).privateView oldPrivate (covered q)
  rw [zero_add,installed] at H
  exact H

def unrestricted :
    Individual.Admissible Unit (Issue.Params old) (Issue.Stmt old × old.PK)
      (Issue.Output old) (Visible.Witness old) where
  prover _ _ := True
  reader _ _ _ := True

/-- The ordinary task scores the chosen statement, without asking how
the returned vector opens the particular submitted commitment. -/
theorem knowledge (q : Rule) (ok : ∀ pk, q pk true) :
    (profile q).task.Knowledge (pure ()) unrestricted 0 := by
  intro T p _
  let reader : (profile q).Reader T := fun _ _ _ => pure (some (witness true))
  refine ⟨reader,trivial,le_of_eq ?_⟩
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z hz h
  simp only [Individual.Task.trial,reader,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟩,_,u,_,t,_,_,rfl,rfl⟩ := hz
  exact h.2 ⟨witness true,rfl,(valid q _ _ _).mpr ⟨ok _,rfl⟩⟩

theorem oldKnowledge : old.task.Knowledge (pure ()) unrestricted 0 :=
  knowledge required (fun _ => rfl)

def packetAt (u x : Bool) : Issue.Output old :=
  (fun _ => flip u x,Fin.cons (α := Slots Unit (fun _ : Fin 1 => Unit)) () (fun _ => ()))

theorem passes (q : Rule) (h : Issue.Params old) (n pk x : Bool) (ok : q pk x) :
    (profile q).task.check () h (item n,pk) (packetAt h.1 x) := by
  refine ⟨⟨?_,fun _ ha => False.elim (List.not_mem_nil ha),?_⟩,fun _ => trivial⟩
  · change q pk (flip h.1 (flip h.1 x))
    exact (congrArg (q pk) (decode h.1 x)).mpr ok
  · intro j
    change flip h.1 x = flip h.1 (flip h.1 (flip h.1 x))
    exact (decode h.1 (flip h.1 x)).symm

def chosen : Individual.Prover Unit (Issue.Params old) (Issue.Stmt old × old.PK)
    (Issue.Output old) Unit where
  coins := pure ()
  choose _ h _ := ((item true,false),packetAt h.1 false)

theorem noWitness (w : Visible.Witness old) :
    ¬ (profile indexed).task.relation () (item true,false) w := by
  intro H
  obtain ⟨off,on⟩ := (valid indexed _ _ _).mp H
  exact Bool.false_ne_true (off.symm.trans on)

theorem errorOne (e : (profile indexed).Reader Unit) :
    (profile indexed).task.error (pure ()) chosen e = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  rintro ⟨⟨⟩,h,⟨⟩,r⟩ _
  refine ⟨passes indexed h true false false rfl,?_⟩
  rintro ⟨w,_,ok⟩
  exact noWitness w ok

theorem noKnowledge (ε : ℝ≥0∞) (small : ε < 1) :
    ¬ (profile indexed).task.Knowledge (pure ()) unrestricted ε := by
  intro H
  obtain ⟨e,_,bound⟩ := H Unit chosen trivial
  exact small.not_ge ((errorOne e).symm.trans_le bound)

/-- Both systems have true inputs, the same predicate implementation,
perfect honest verification and exact simulation. Old whole knowledge
and new credential knowledge do not entail new whole knowledge. -/
theorem separation :
    (∀ n : Bool, old.task.relation () (item n,true) (witness true) ∧
      (profile indexed).task.relation () (item n,true) (witness true)) ∧
    Exchange.Shared.Transfer.Covered old (changeTo indexed) ∧
    (∀ z pk w, (profile indexed).task.relation () (z,pk) w →
      old.task.relation () (z,pk) w ∧
      old.protocol.honest () (z,pk) w = (profile indexed).protocol.honest () (z,pk) w) ∧
    Composite.Secure old.c (fun _ => True) 0 ∧
    old.protocol.Complete ∧ (profile indexed).protocol.Complete ∧
    old.protocol.Private 0 ∧ (profile indexed).protocol.Private 0 ∧
    old.task.Knowledge (pure ()) unrestricted 0 ∧
    Laws (coreSystem old.c (authentication indexed) (core indexed))
      (allPrograms Input Cred) 0 0 ∧
    (∀ ε : ℝ≥0∞, ε < 1 → ¬ (profile indexed).task.Knowledge (pure ()) unrestricted ε) :=
  ⟨fun n => ⟨(valid required (item n) _ _).mpr ⟨rfl,rfl⟩,(valid indexed (item n) _ _).mpr ⟨rfl,rfl⟩⟩,
    covered indexed,coveredView indexed,binding,complete required,complete indexed,
    oldPrivate,transferredPrivacy indexed,oldKnowledge,coreLaws indexed,noKnowledge⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.TransferBit
