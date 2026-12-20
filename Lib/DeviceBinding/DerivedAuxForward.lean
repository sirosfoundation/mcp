-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedAuxiliary
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-! # Forwarding auxiliary calls through the ideal tuple reduction -/

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec ENNReal Socket

/-- Embed a base program at its designated left port. -/
def forwardBase {B U A : Type} {base : OracleSpec B} {aux : OracleSpec U}
    (pc : OracleComp base A) : OracleComp (base + aux) A :=
  simulateQ (fun t => (liftM ((base + aux).query (.inl t)) : OracleComp (base + aux) _)) pc

private theorem inlineImpl_forwardBase {B U S A : Type} {base : OracleSpec B} {aux : OracleSpec U}
    [MonadLiftT (OracleQuery unifSpec) (OracleQuery base)]
    (handler : QueryImpl aux (StateT S ProbComp)) (pc : OracleComp base A) (st : S) :
    (simulateQ (inlineImpl handler) (forwardBase pc)).run st = (fun v => (v, st)) <$> pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp [forwardBase]
  | query_bind t next ih =>
      simp only [forwardBase, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        inlineImpl, StateT.run_lift, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v

variable {H Root Index Word U S Out : Type} {aux : OracleSpec U}
variable [DecidableEq Root] [DecidableEq Index] [SampleableType Word] [Inhabited Word]

abbrev TranslationCache (Root Index Word : Type) :=
  Cache Root (Index → Word) × Cache (Root × Index) Word

/-- Apply the original derived translation to the base port and forward each
auxiliary query unchanged to its auxiliary port. -/
def forwardImpl :
    QueryImpl (Source H Root Index Word aux)
      (StateT (TranslationCache Root Index Word) (OracleComp (Target H Root Index Word aux)))
  | .inl t => fun st => forwardBase ((Socket.translateImpl t).run st)
  | .inr t => StateT.lift ((Target H Root Index Word aux).query (.inr t))

def emptyTranslation : TranslationCache Root Index Word := (fun _ => none, fun _ => none)

/-- The translated adversary, with its local derivation bookkeeping hidden. -/
def forward (p : OracleComp (Source H Root Index Word aux) Out) :
    OracleComp (Target H Root Index Word aux) Out :=
  Prod.fst <$> (simulateQ forwardImpl p).run emptyTranslation

private theorem forwardImpl_liftRight {A : Type}
    (pc : OracleComp aux A) (st : TranslationCache Root Index Word) :
    (simulateQ forwardImpl (liftComp pc (Source H Root Index Word aux))).run st =
      (fun z => (z, st)) <$> liftComp pc (Target H Root Index Word aux) := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
      rw [liftComp_bind, liftComp_bind]
      change (simulateQ forwardImpl (liftM ((Source H Root Index Word aux).query (.inr t)) >>=
        fun u => liftComp (next u) (Source H Root Index Word aux))).run st =
          (fun z => (z, st)) <$> (liftM ((Target H Root Index Word aux).query (.inr t)) >>=
            fun u => liftComp (next u) (Target H Root Index Word aux))
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, forwardImpl, StateT.run_lift]
      simp only [map_bind, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u

/-- An auxiliary-only verifier suffix needs no new derived translation state. -/
theorem forward_bind_aux {A : Type} (p : OracleComp (Source H Root Index Word aux) Out)
    (tail : Out → OracleComp aux A) :
    forward (p >>= fun o => liftComp (tail o) (Source H Root Index Word aux)) =
      (forward p >>= fun o => liftComp (tail o) (Target H Root Index Word aux)) := by
  unfold forward
  simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left, forwardImpl_liftRight,
    Functor.map_map]
  exact bind_congr fun _ => id_map _

private theorem translateImpl_coins {A : Type} (draw : ProbComp A)
    (st : TranslationCache Root Index Word) :
    (simulateQ Socket.translateImpl (liftComp draw (TwoSpec H Root Index Word))).run st =
      (fun z => (z, st)) <$> liftComp draw (TupleSpec H Root Index Word) := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind, liftComp_bind]
      change (simulateQ Socket.translateImpl
        (liftM ((TwoSpec H Root Index Word).query (.inl (.inl n))) >>= fun coin =>
          liftComp (next coin) (TwoSpec H Root Index Word))).run st =
        (fun z => (z, st)) <$> (liftM ((TupleSpec H Root Index Word).query (.inl n)) >>= fun coin =>
          liftComp (next coin) (TupleSpec H Root Index Word))
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, Socket.Derived.translateImpl_run_coin]
      simp only [map_bind, bind_assoc, pure_bind]
      exact bind_congr fun z => ih z

private def combinedImpl (handler : QueryImpl aux (StateT S ProbComp)) :
    QueryImpl (Source H Root Index Word aux)
      (StateT (S × TranslationCache Root Index Word) (OracleComp (TupleSpec H Root Index Word)))
  | .inl t => fun st => (fun z => (z.1, st.1, z.2)) <$> (Socket.translateImpl t).run st.2
  | .inr t => fun st => (fun z => (z.1, z.2, st.2)) <$>
      liftComp ((handler t).run st.1) (TupleSpec H Root Index Word)

private def swapCacheImpl {B : Type} {spec : OracleSpec B} {S T : Type}
    {M : Type → Type} [Functor M] (handler : QueryImpl spec (StateT (S × T) M)) :
    QueryImpl spec (StateT (T × S) M) :=
  fun q st => Prod.map id Prod.swap <$> (handler q).run st.swap

private theorem composeInline (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S)
    (st : TranslationCache Root Index Word) :
    (simulateQ Socket.translateImpl (inline handler p start)).run st =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (combinedImpl handler) p).run (start, st) := by
  refine simulateQ_StateT_StateT_compose (inlineImpl handler) Socket.translateImpl (combinedImpl handler)
    ?_ p start st
  intro t s c
  cases t with
  | inl t =>
      rw [inlineImpl, StateT.run_lift, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      simp only [simulateQ_pure, StateT.run_pure, combinedImpl,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
  | inr t =>
      change (simulateQ Socket.translateImpl
        (liftComp ((handler t).run s) (TwoSpec H Root Index Word))).run c = _
      rw [translateImpl_coins]
      simp [combinedImpl, Functor.map_map]

private theorem composeForward (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    inline handler (forward p) start =
      (fun z => (z.1, z.2.2)) <$> (simulateQ (swapCacheImpl (combinedImpl handler)) p).run
        (emptyTranslation, start) := by
  have he := simulateQ_StateT_StateT_compose forwardImpl (inlineImpl handler)
    (swapCacheImpl (combinedImpl handler)) (fun t c s => ?_) p emptyTranslation start
  · unfold inline forward
    rw [simulateQ_map, StateT.run_map, he, Functor.map_map]
  cases t with
  | inl t =>
      let pc : OracleComp (TupleSpec H Root Index Word) _ := (Socket.translateImpl t).run c
      change (simulateQ (inlineImpl handler) (forwardBase pc)).run s = _
      rw [inlineImpl_forwardBase]
      simp [swapCacheImpl, combinedImpl, StateT.run, Functor.map_map, Prod.map, pc]

  | inr t =>
      rw [forwardImpl, StateT.run_lift, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      simp only [simulateQ_pure, StateT.run_pure]
      change (do
        let z ← liftComp ((handler t).run s) (TupleSpec H Root Index Word)
        pure ((z.1, c), z.2)) = _
      simp only [swapCacheImpl, combinedImpl, map_eq_bind_pure_comp,
        Function.comp_def, Prod.map, Prod.swap, id_eq, StateT.run, bind_assoc, pure_bind]

/-- Auxiliary interpretation commutes exactly with the ideal tuple translation,
with the chronological auxiliary state retained across the whole run. -/
theorem inline_forward_eq (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    inline handler (forward p) start = Socket.translate (inline handler p start) := by
  rw [composeForward]
  unfold Socket.translate
  rw [composeInline, Functor.map_map]
  have h := map_run_simulateQ_eq_of_query_map_eq (combinedImpl handler)
    (swapCacheImpl (combinedImpl handler)) Prod.swap (fun t s => by rfl) p
    (start, emptyTranslation)
  simp only [Prod.swap] at h
  rw [← h, Functor.map_map]
  rfl

end DeviceBinding.DerivedAuxiliary
