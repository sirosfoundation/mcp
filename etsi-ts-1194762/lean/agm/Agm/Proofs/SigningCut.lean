-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.KeyedSigning

/-! # Stopping a signing-hash client at its first key-revealing query -/

namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {ι Key α S : Type} {spec : OracleSpec ι}

def cutAtKey (guess : ι → Option Key) (p : OracleComp spec α) : OracleComp spec (Key ⊕ α) :=
  OracleComp.recOn (motive := fun _ => OracleComp spec (Key ⊕ α)) p
    (fun a => pure (.inr a))
    (fun q _ rec => match guess q with
      | some x => pure (.inl x)
      | none => (liftM (spec.query q) : OracleComp spec _) >>= rec)

theorem cutAtKey_pure (guess : ι → Option Key) (a : α) :
    cutAtKey (spec := spec) guess (pure a) = pure (.inr a) := rfl

theorem cutAtKey_query (guess : ι → Option Key) (q : ι) (next : spec.Range q → OracleComp spec α) :
    cutAtKey guess ((liftM (spec.query q) : OracleComp spec _) >>= next) =
      match guess q with
      | some x => pure (.inl x)
      | none => (liftM (spec.query q) : OracleComp spec _) >>= fun a => cutAtKey guess (next a) := rfl

/-- Count a stopped execution as success. This upper-bounds every original
success event, including adaptive queries and arbitrary initial state. -/
theorem full_le_cut (guess : ι → Option Key) (impl : QueryImpl spec (StateT S ProbComp))
    (p : OracleComp spec α) (init : S) (win : α → Prop) :
    Pr{let z ← ((simulateQ impl p).run init)}[win z.1] ≤
      Pr{let z ← ((simulateQ impl (cutAtKey guess p)).run init)}[z.1.elim (fun _ => True) win] := by
  induction p using OracleComp.inductionOn generalizing init with
  | pure a => simp [cutAtKey_pure, prEvent_norm]
  | query_bind q next ih =>
    rw [cutAtKey_query]
    cases h : guess q with
    | some x =>
      simp only [simulateQ_pure, StateT.run_pure, Sum.elim_inl, prEvent_norm]
      simp
    | none =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, prEvent_norm]
      apply prEvent_bind_mono_of_support
      intro z _
      exact ih z.1 z.2

/-- Count a stopped execution as failure. Every surviving success occurred
in the original execution, with exactly the same output. -/
theorem cut_le_full (guess : ι → Option Key) (impl : QueryImpl spec (StateT S ProbComp))
    (p : OracleComp spec α) (init : S) (win : α → Prop) :
    Pr{let z ← ((simulateQ impl (cutAtKey guess p)).run init)}[z.1.elim (fun _ => False) win] ≤
      Pr{let z ← ((simulateQ impl p).run init)}[win z.1] := by
  induction p using OracleComp.inductionOn generalizing init with
  | pure a => simp [cutAtKey_pure, prEvent_norm]
  | query_bind q next ih =>
    rw [cutAtKey_query]
    cases h : guess q with
    | some x => simp [prEvent_norm]
    | none =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, prEvent_norm]
      apply prEvent_bind_mono_of_support
      intro z _
      exact ih z.1 z.2

end Agm.Bbs
