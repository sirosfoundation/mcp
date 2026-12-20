-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPrivacyReuse

/-! A fair opening bit is part of the local witness but is sampled inside
the full presentation. Only the predicate copies this bit. All comparisons
retain the public setup. This example concerns privacy alone. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Independent OracleComp OracleSpec ENNReal MeasureTheory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- A common simulator for two disjoint laws misses at least one by half. -/
theorem half_of_disjoint {A : Type} (p : Bool → ProbComp A)
    (gap : distance (p false) (p true) = 1) (s : ProbComp A) :
    ∃ b, 1 / 2 ≤ distance (p b) s := by
  let : MeasurableSpace A := ⊤
  have H : 1 ≤ distance (p false) s + distance (p true) s := by
    rw [← gap]
    exact (measureETVDist_triangle _ s _).trans
      (add_le_add le_rfl (measureETVDist_comm _ _).le)
  rcases le_total (distance (p false) s) (distance (p true) s) with a|a
  · refine ⟨true,(ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_⟩
    rw [mul_two]
    exact H.trans (add_le_add a le_rfl)
  · refine ⟨false,(ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_⟩
    rw [mul_two]
    exact H.trans (add_le_add le_rfl a)

namespace OpeningBit

def commit : Commitment Unit Bool Unit Unit where
  setup := pure ()
  coins _ := $ᵗ Bool
  apply _ _ _ := ()
  dummy _ := pure ()

def desc : Description where
  F := Unit
  R := Bool
  U := Unit
  G := Unit
  PK := Unit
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
  dummy := ()
  verify _ _ _ := True
  phi _ _ _ _ _ := True
  core := ⟨pure (),fun _ _ _ _ => True,fun _ _ _ _ => pure (),pure (),fun _ _ _ => pure ()⟩
  plugins _ := ⟨pure (),fun _ _ _ _ => True,
    fun _ _ _ w => pure (w.1 0).2,pure (),fun _ _ _ => $ᵗ Bool⟩

def item : Issue.Stmt desc where
  context := ()
  disclosed := []
  committed := id
  pick _ := id
  input _ := ()
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_id

def witness : Visible.Witness desc := (fun _ => (),(),fun _ => ())

theorem valid : desc.task.relation () (item,()) witness :=
  ⟨trivial,fun _ h => False.elim (List.not_mem_nil h),fun _ => trivial⟩

/-- Both sides include the commitment parameters, both proof setups, the
commitment vector and both proof outputs. Only the predicate bit varies. -/
theorem exactLaw (z : Issue.Stmt desc) (k : desc.PK) (w : Visible.Witness desc) :
    desc.protocol.honest () (z,k) w =ᵈ desc.protocol.fake () (z,k) := by
  simp only [SystemProof.honest,SystemProof.fake,Description.protocol,algorithms,packet,
    publicSetup,simulatedSetup,present,simulate,Commitment.zeros,Commitment.tape,
    Commitment.withDummy,desc,commit,packages,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_def]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Bool) _).symm
  refine EvalDistEq.bind_right ($ᵗ Bool) fun b => ?_
  have h : z.pick (0 : Fin 1) (0 : Fin 1) = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
  rw [h]
  rfl

theorem joint : desc.protocol.Private 0 := by
  rintro _ ⟨z,k⟩ w _
  let : MeasurableSpace (Visible.Full desc) := ⊤
  exact (measureETVDist_congr (exactLaw z k w) EvalDistEq.rfl).trans_le
    (measureETVDist_self _).le

abbrev slot := pluginSystems desc.c desc.phi desc.plugins (0 : Fin 1)
def statement := predicateInput item (0 : Fin 1) (fun _ => ())
def opened (b : Bool) : EvidenceAt Unit Bool Unit 1 := (fun _ => ((),b),())

theorem opening_valid (b : Bool) : slot.task.relation () statement (opened b) :=
  ⟨fun _ => rfl,trivial⟩

theorem local_law (b : Bool) :
    slot.proof.honest () statement (opened b) = (pure ((),b) : ProbComp (Unit × Bool)) := by
  change packet (pure ()) (fun _ => pure b) = _
  simp [packet]

theorem gap : distance (slot.proof.honest () statement (opened false))
    (slot.proof.honest () statement (opened true)) = 1 := by
  rw [local_law,local_law]
  change distance (pure ((),false) : ProbComp (Unit × Bool)) (pure ((),true)) = 1
  let : MeasurableSpace (Unit × Bool) := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h := prEvent_le_prEvent_add_measureETVDist
    (pure ((),false) : ProbComp (Unit × Bool)) (pure ((),true))
    (fun z => z.2 = false) Measurable.of_discrete
  simpa [distance] using h

/-- At one fixed public input the simulator may choose any joint law of
its parameter and proof, including correlated randomized choices. -/
theorem worstCase (s : ProbComp (Unit × Bool)) :
    ∃ b : Bool, slot.task.relation () statement (opened b) ∧
      1 / 2 ≤ distance (slot.proof.honest () statement (opened b)) s := by
  obtain ⟨b,h⟩ := half_of_disjoint (fun b => slot.proof.honest () statement (opened b)) gap s
  exact ⟨b,opening_valid b,h⟩

theorem separation :
    desc.task.relation () (item,()) witness ∧ desc.protocol.Private 0 ∧
    ∀ s : ProbComp (Unit × Bool), ∃ b : Bool, slot.task.relation () statement (opened b) ∧
      1 / 2 ≤ distance (slot.proof.honest () statement (opened b)) s :=
  ⟨valid,joint,worstCase⟩

end OpeningBit
end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
