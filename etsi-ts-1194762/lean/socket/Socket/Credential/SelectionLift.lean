-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectionCore

/-! # Lifting the original view with an independent public label

The new real and simulated setup laws keep the original public
parameters. All commitments and predicate proofs are retained.
This transfer starts with a privacy bound on the entire original
presentation, requiring no extra assumptions on local games. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual
open Issue
variable (d : Description) {I : Type} [DecidableEq I]
    (seed : ProbComp I) (label : d.Context → I) (bit : Values d → Bool)

local notation "D" => (Exchange.install d (alt d seed label bit))

def augment (i : I) (b : Bool) (v : Params d × Output d) : Params D × Output D :=
  ((v.1.1, Fin.cons (α := Slots (d.S₀ × I) d.S) (v.1.2 0,i) (fun j => v.1.2 j.succ)),
   (v.2.1, Fin.cons (α := Slots (d.Y₀ × Bool) d.Y) (v.2.2 0,b) (fun j => v.2.2 j.succ)))

omit [DecidableEq I] in
theorem moveUp {A B C : Type} (p : ProbComp A) (q : ProbComp B)
    (k : A → B → I → ProbComp C) :
    (do let a ← p
        let b ← q
        let i ← seed
        k a b i) =ᵈ
      (do let i ← seed
          let a ← p
          let b ← q
          k a b i) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap p seed
    (fun a i => do let b ← q; k a b i))
  refine EvalDistEq.bind_right p fun a => ?_
  exact EvalDistEq.bind_bind_swap q seed (k a)

variable (z : Stmt d) (pk : d.PK) (w : Collusion.Input d)

theorem real_law :
    (D).protocol.honest () (z,pk) w =ᵈ
      (do let i ← seed
          let v ← d.protocol.honest () (z,pk) w
          pure (augment d seed label bit i (if i = label z.context then bit w.1 else false) v)) := by
  simp only [SystemProof.honest,Description.protocol,algorithms,packet,publicSetup,
    present,Exchange.install,alt,annotate,augment,coreInput,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.trans (moveUp seed d.c.setup d.core.setup _) ?_
  exact EvalDistEq.rfl

theorem fake_law :
    (D).protocol.fake () (z,pk) =ᵈ
      (do let i ← seed
          let v ← d.protocol.fake () (z,pk)
          pure (augment d seed label bit i false v)) := by
  simp only [SystemProof.fake,Description.protocol,algorithms,packet,simulatedSetup,
    simulate,Exchange.install,alt,annotate,augment,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.trans (moveUp seed d.c.setup d.core.simulated _) ?_
  exact EvalDistEq.rfl

theorem private_transfer (δ η : ℝ≥0∞)
    (priv : d.protocol.Private δ) (rare : ∀ i, Pr{let j ← seed}[j = i] ≤ η) :
    (D).protocol.Private (η + δ) := by
  rintro ⟨⟩ ⟨z,pk⟩ w ok
  let : MeasurableSpace I := ⊤
  let : MeasurableSpace (Params d × Output d) := ⊤
  let : MeasurableSpace (Params D × Output D) := ⊤
  let P := d.protocol.honest () (z,pk) w
  let Q := d.protocol.fake () (z,pk)
  let f := fun i : I => do
    let v ← P
    pure (augment d seed label bit i (if i = label z.context then bit w.1 else false) v)
  let g := fun i : I => do
    let v ← Q
    pure (augment d seed label bit i false v)
  refine (measureETVDist_congr (real_law d seed label bit z pk w)
    (fake_law d seed label bit z pk)).trans_le ?_
  have step := measureETVDist_bind_bind_le_of_bad seed f g
    Measurable.of_discrete Measurable.of_discrete
    (bad := {i | i = label z.context}) MeasurableSet.of_discrete δ (by
      refine ae_evalDist_of_forall_mem_support seed (fun i _ safe => ?_)
      have ne : i ≠ label z.context := safe
      simp only [f,g,ne,ite_false]
      exact (Session.postprocess P Q (fun v => pure (augment d seed label bit i false v))).trans
        (priv () (z,pk) w ok))
  refine step.trans (add_le_add ?_ (mul_le_of_le_one_right' (evalDist_apply_le_one seed _)))
  rw [← prEvent_eq_evalDist_of_discrete seed (fun i => i = label z.context)]
  exact rare _

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest
