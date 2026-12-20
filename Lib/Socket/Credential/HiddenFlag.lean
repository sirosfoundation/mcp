-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OpeningBit
import Socket.Credential.MarginalCommitment

/-! A hidden flag restricted by the old verification relation. Both cores
have exact local simulation. The unchanged predicate reveals the flag.
The example isolates coverage in the privacy implication. No binding,
knowledge, or signature hardness property is used or claimed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.HiddenFlag
open Independent OracleComp OracleSpec ENNReal MeasureTheory
open MarginalExample (flip)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- XOR with a fresh fair mask. The public setup bit is independent. -/
def commit : Commitment Bool Bool Bool Bool where
  setup := $ᵗ Bool
  coins _ := $ᵗ Bool
  apply _ b r := flip r b
  dummy _ := $ᵗ Bool

private theorem uniform (b : Bool) : (fun r => flip r b) <$> ($ᵗ Bool) =ᵈ ($ᵗ Bool) := by
  simpa only [MarginalExample.commitment,map_eq_bind_pure_comp,pure_bind,Function.comp_def] using MarginalExample.marginal b

theorem publicHiding : commit.PublicHiding := by
  intro a b
  exact EvalDistEq.bind_right commit.setup fun u =>
    ((uniform a).trans (uniform b).symm).map (Prod.mk u)

def old : Description where
  F := Bool
  R := Bool
  U := Bool
  G := Bool
  PK := Bool
  A := Unit
  Context := Unit
  L := 1
  N := 1
  P := 1
  width _ := 1
  Public _ := Unit
  Aux _ := Unit
  S₀ := Unit
  Y₀ := Unit
  S _ := Unit
  Y _ := Bool
  c := commit
  dummy := false
  verify _ m _ := m 0 = true
  phi _ _ _ _ _ := True
  core := ⟨pure (),fun _ _ _ _ => True,fun _ _ _ _ => pure (),pure (),fun _ _ _ => pure ()⟩
  plugins _ := ⟨pure (),fun _ _ _ _ => True,
    fun _ _ _ w => pure (w.1 0).1,pure (),fun _ _ _ => pure true⟩

def replace : Exchange.Core old where
  PK := Bool
  A := Unit
  S := Unit
  Y := Unit
  verify _ _ _ := True
  prove := old.core

abbrev target := Exchange.install old replace

def item : Issue.Stmt old where
  context := ()
  disclosed := []
  committed := id
  pick _ := id
  input _ := ()
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_id

def witness (b : Bool) : Visible.Witness old := (fun _ => b,(),fun _ => ())

theorem oldOnly (pk : old.PK) (m : Issue.Values old) (a : old.A) :
    old.verify pk m a ↔ m (0 : Fin 1) = true := Iff.rfl

theorem oldValid (pk : Bool) : old.task.relation () (item,pk) (witness true) :=
  ⟨rfl,fun _ h => False.elim (List.not_mem_nil h),fun _ => trivial⟩

theorem newValid (pk b : Bool) : target.task.relation () (item,pk) (witness b) :=
  ⟨trivial,fun _ h => False.elim (List.not_mem_nil h),fun _ => trivial⟩

theorem noCoverage : ¬ Exchange.Shared.Transfer.Covered old replace := by
  intro cover
  obtain ⟨pk,m,a,h,_,same⟩ := cover item true (witness false) (newValid true false)
  have f : m (0 : Fin 1) = false := same (0 : Fin 1)
  exact Bool.false_ne_true (f.symm.trans ((oldOnly pk m a).mp h))

theorem samePlugin : target.plugins = old.plugins ∧ target.c = old.c ∧
    target.dummy = old.dummy ∧ item.disclosed = [] ∧ item.committed (0 : Fin 1) = (0 : Fin 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem oldCore : (coreSystem old.c old.verify old.core).proof.Private 0 := by
  intro u x w _
  exact (distance_self _).le

theorem newCore : (coreSystem target.c target.verify target.core).proof.Private 0 := by
  intro u x w _
  exact (distance_self _).le

/-- Actual full view, including the public parameter and masked commitment. -/
def record (b u v : Bool) : Visible.Full old :=
  ((u,Fin.cons (α := Slots Unit (fun _ : Fin 1 => Unit)) () (Fin.cons (α := fun _ : Fin 1 => Unit) () (fun i => i.elim0))),
    (fun _ => v),Fin.cons (α := Slots Unit (fun _ : Fin 1 => Bool)) () (Fin.cons (α := fun _ : Fin 1 => Bool) b (fun i => i.elim0)))

def output (b : Bool) : ProbComp (Visible.Full old) := do
  let u ← $ᵗ Bool
  record b u <$> ($ᵗ Bool)

theorem honest_law (z : Issue.Stmt old) (pk : Bool) (w : Visible.Witness old) :
    old.protocol.honest () (z,pk) w =ᵈ output (w.1 (0 : Fin 1)) := by
  simp only [SystemProof.honest,Description.protocol,algorithms,packet,publicSetup,
    present,Commitment.tape,old,commit,packages,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_def,output]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun u => ?_
  refine EvalDistEq.trans ?_ ((uniform (w.1 (0 : Fin 1))).map (record (w.1 (0 : Fin 1)) u))
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun r => ?_
  have C : z.committed = fun _ => (0 : Fin 1) := funext fun _ => @Subsingleton.elim (Fin 1) _ _ _
  rw [C]
  have F : (Fin.cons (α := fun _ : Fin 1 => Bool) r (fun i => i.elim0)) = fun _ => r := by
    funext j
    fin_cases j
    rfl
  rw [F]
  rfl

theorem fake_law (z : Issue.Stmt old) (pk : Bool) :
    old.protocol.fake () (z,pk) =ᵈ output true := by
  simp only [SystemProof.fake,Description.protocol,algorithms,packet,simulatedSetup,
    simulate,Commitment.zeros,Commitment.withDummy,old,commit,packages,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,output]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun u => ?_
  refine EvalDistEq.trans ?_ ((uniform false).map (record true u))
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun r => ?_
  have F : (Fin.cons (α := fun _ : Fin 1 => Bool) (flip r false) (fun i => i.elim0))
      = fun _ => flip r false := by
    funext j
    fin_cases j
    rfl
  rw [F]
  rfl

theorem earlier (z : Issue.Stmt old) (pk : Bool) (w : Visible.Witness old)
    (ok : old.task.relation () (z,pk) w) :
    old.protocol.honest () (z,pk) w =ᵈ old.protocol.fake () (z,pk) := by
  have E := honest_law z pk w
  rw [(oldOnly pk w.1 w.2.1).mp ok.1] at E
  exact E.trans (fake_law z pk).symm

theorem exactOld : old.protocol.Private 0 := by
  rintro _ ⟨z,pk⟩ w ok
  let : MeasurableSpace (Visible.Full old) := ⊤
  exact (measureETVDist_congr (earlier z pk w ok) EvalDistEq.rfl).trans_le
    (measureETVDist_self _).le

def seen (z : Visible.Full old) : Bool := z.2.2 (Fin.succ (0 : Fin 1))

theorem distinguish (pk : Bool) :
    distance (target.protocol.honest () (item,pk) (witness false))
      (target.protocol.honest () (item,pk) (witness true)) = 1 := by
  let : MeasurableSpace (Visible.Full old) := ⊤
  change distance (old.protocol.honest () (item,pk) (witness false))
    (old.protocol.honest () (item,pk) (witness true)) = 1
  unfold distance
  rw [measureETVDist_congr (honest_law item pk (witness false)) (honest_law item pk (witness true))]
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h := prEvent_le_prEvent_add_measureETVDist (output false) (output true)
    (fun z => seen z = false) Measurable.of_discrete
  have test (b u v : Bool) : seen (record b u v) = b := rfl
  simp [output,test] at h
  exact h

theorem anySimulator (pk : Bool) (s : ProbComp (Visible.Full target)) :
    ∃ b : Bool, target.task.relation () (item,pk) (witness b) ∧
      1 / 2 ≤ distance (target.protocol.honest () (item,pk) (witness b)) s := by
  obtain ⟨b,h⟩ := half_of_disjoint
    (fun b => target.protocol.honest () (item,pk) (witness b)) (distinguish pk) s
  exact ⟨b,newValid pk b,h⟩

theorem counterexample :
    commit.PublicHiding ∧
    (coreSystem old.c old.verify old.core).proof.Private 0 ∧
    (coreSystem target.c target.verify target.core).proof.Private 0 ∧
    (∀ pk, old.task.relation () (item,pk) (witness true)) ∧ old.protocol.Private 0 ∧
    ¬ Exchange.Shared.Transfer.Covered old replace ∧
    (∀ pk b : Bool, target.task.relation () (item,pk) (witness b)) ∧
    (∀ pk : Bool, distance (target.protocol.honest () (item,pk) (witness false))
      (target.protocol.honest () (item,pk) (witness true)) = 1) ∧
    (∀ (pk : Bool) (s : ProbComp (Visible.Full target)), ∃ b : Bool,
      target.task.relation () (item,pk) (witness b) ∧
        1 / 2 ≤ distance (target.protocol.honest () (item,pk) (witness b)) s) :=
  ⟨publicHiding,oldCore,newCore,oldValid,exactOld,noCoverage,newValid,distinguish,anySimulator⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.HiddenFlag
