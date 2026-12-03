-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestSigning

/-! # Logical routing for the per-message binding table

The per-message hybrid records which message most recently returned each
digest. A raw binding query at a recorded digest reads that message's row.
A raw query at an unrecorded digest uses a separate fallback cache. Repeating
an inner query restores ownership for its original message if two messages
share a digest. The routing rule is part of the full hybrid, including the
states reached after the collision charged by the statistical bridge.
-/

namespace DeviceBinding.InnerDigestLogical

open OracleComp OracleSpec Socket

variable {Msg Tail Out : Type} [DecidableEq Msg] [DecidableEq Tail]

abbrev Row (Tail : Type) := Tail → BindingDigest
abbrev Tuple (Tail : Type) := BindingDigest × Row Tail

structure EagerState (Msg Tail : Type) where
  owners : Cache BindingDigest (Msg × Row Tail)
  blind : Cache (BindingDigest × Tail) BindingDigest
  tables : Cache Msg (Tuple Tail)

def EagerState.empty : EagerState Msg Tail := ⟨fun _ => none, fun _ => none, fun _ => none⟩

/-- The state used by the socket bridge after forgetting the message owner names. -/
def EagerState.project (s : EagerState Msg Tail) :
    (Cache BindingDigest (Row Tail) × Cache (BindingDigest × Tail) BindingDigest) × Cache Msg (Tuple Tail) :=
  ((fun digest => (s.owners digest).map Prod.snd, s.blind), s.tables)

/-- The per-message table handler with explicit reverse ownership. -/
noncomputable def eager [Fintype Tail] :
    QueryImpl (InnerSpec Msg Tail) (StateT (EagerState Msg Tail) ProbComp)
  | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
  | .inl (.inr msg) => fun st => do
      let (reply, tables) ← (roStep msg).run st.tables
      pure (reply.1, ⟨Function.update st.owners reply.1 (some (msg, reply.2)), st.blind, tables⟩)
  | .inr key => fun st => match st.owners key.1 with
      | some (_, row) => pure (row key.2, st)
      | none => (fun r => (r.1, {st with blind := r.2})) <$> (roStep key).run st.blind

private theorem eager_project [Fintype Tail] (t : (InnerSpec Msg Tail).Domain) (st : EagerState Msg Tail) :
    Prod.map id EagerState.project <$> (eager t).run st = (Socket.Derived.compImpl t).run st.project := by
  rcases t with (n | msg) | key
  · simp only [eager, EagerState.project, Socket.Derived.compImpl, translateImpl,
      StateT.run_lift, StateT.run_mk]
    rfl
  · change (Prod.map id EagerState.project <$> ((roStep msg).run st.tables >>= fun z =>
      pure (z.1.1, ⟨Function.update st.owners z.1.1 (some (msg, z.1.2)), st.blind, z.2⟩))) = _
    rw [Socket.Derived.compImpl_root_run]
    simp only [map_bind, map_pure]
    apply bind_congr
    intro z
    have update : (fun digest => (Function.update st.owners z.1.1 (some (msg, z.1.2)) digest).map Prod.snd) =
        Function.update (fun digest => (st.owners digest).map Prod.snd) z.1.1 (some z.1.2) := by
      funext digest
      by_cases h : digest = z.1.1 <;> simp [h]
    simp [EagerState.project, update]
  · rcases key with ⟨r, i⟩
    simp only [Socket.Derived.compImpl, StateT.run_mk]
    rw [Socket.Derived.translateImpl_run_deriv]
    change Prod.map id EagerState.project <$> (match st.owners r with
      | some (_, row) => pure (row i, st)
      | none => (fun (z : BindingDigest × Cache (BindingDigest × Tail) BindingDigest) => (z.1, {st with blind := z.2})) <$> (roStep (r, i)).run st.blind) = _
    cases own : st.owners r with
    | none =>
      cases memo : st.blind (r, i) with
      | none =>
        rw [Socket.roStep_run_fresh (r, i) st.blind memo]
        simp only [EagerState.project, own, memo, Option.map_none,
          simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, roImpl_liftComp,
          bind_map_left, map_bind, map_pure, Functor.map_map]
        rfl
      | some value =>
        rw [Socket.Derived.roStep_run_cached (r, i) st.blind memo]
        simp only [EagerState.project, own, memo, Option.map_none,
          simulateQ_pure, StateT.run_pure, map_pure]
        rfl
    | some row =>
      simp only [EagerState.project, own, Option.map_some, simulateQ_pure, StateT.run_pure, map_pure]
      rfl

/-- Explicit message owners give exactly the per-message tuple game's output
for every adaptive caller. The equivalence includes raw digest prequeries and
last-reader ownership at a collision. -/
theorem eager_out [Fintype Tail] (P : OracleComp (InnerSpec Msg Tail) Out) :
    Prod.fst <$> (simulateQ eager P).run EagerState.empty =
      Prod.fst <$> (simulateQ roImpl (translate P)).run (fun _ => none) := by
  unfold translate
  have h := map_run_simulateQ_eq_of_query_map_eq eager Socket.Derived.compImpl
    EagerState.project eager_project P EagerState.empty
  have h' := congrArg (fun r => Prod.fst <$> r) h
  simp only [Functor.map_map] at h'
  change Prod.fst <$> (simulateQ eager P).run EagerState.empty = _ at h'
  have he := simulateQ_StateT_StateT_compose translateImpl roImpl Socket.Derived.compImpl
    Socket.Derived.compImpl_bridge P (fun _ => none, fun _ => none) (fun _ => none)
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  rw [h']
  change _ = _
  rw [he, Functor.map_map]
  rfl

end DeviceBinding.InnerDigestLogical
