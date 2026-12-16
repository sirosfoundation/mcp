-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedRetrySession
import Socket.Credential.OrderedQuery

/-! # A query-only continuation of the probe

After the first call, read the branch and its selected child. Request an
extra verifier read precisely when the child is true. Keep both replies.
After the next call read the child again on refusal or the verifier's
audit address on release. No client receives a table argument.
-/

namespace Socket.Credential.OrderedProbe.Reader
open OracleComp OracleSpec FiniteProbe Ordered.Repeated Session.Queries
set_option maxHeartbeats 1500000

abbrev Memory := Bool × Bool
abbrev ReplyView := Published Bool Reply
abbrev Trace := Transcript Memory Bool ReplyView

def inspect : Turn Memory Key Bool Bool ReplyView where
  ask _ := do
    let b ← ask .branch
    let y ← ask (.child b)
    pure (y,b,y)
  queries := 2
  bound := by
    intro _
    have fee (h : Key) :
        IsQueryBoundP (ask h) (· matches .inr _) 1 :=
      (isQueryBoundP_query_iff _ _ 1).mpr (fun _ => Nat.one_pos)
    exact isQueryBoundP_bind (n := 1) (m := 1) (fee .branch) (fun b _ =>
      isQueryBoundP_bind (n := 1) (m := 0) (fee (.child b)) (fun _ _ => isQueryBoundP_pure _ _ 0))
  observe s _ _ := s

def readback : Test Memory Key Bool Bool ReplyView Bool where
  final tr := ask (if tr.2.2 then .audit else .child tr.2.1)
  queries := 1
  bound _ := (isQueryBoundP_query_iff _ _ 1).mpr (fun _ => Nat.one_pos)

def live (m : Bool) := project announcement (held plan wallet m)

def trace (b y : Bool) (a : ReplyView) : Trace := ([(y,(b,y),a)],b,y)

theorem inspect_law (p c b y : Bool) (s : Memory) :
    let σ := written p c b y
    (simulateQ roImpl (inspect.ask s)).run σ = pure ((y,b,y),σ) := by
  simp only [inspect,ask,simulateQ_bind,simulateQ_spec_query,roImpl,StateT.run_bind]
  rw [Derived.roStep_run_cached _ _ (v := b) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := y) (by exact Function.update_self _ _ _),pure_bind]
  rfl

theorem turn_law (m p c b y : Bool) (s : Memory) :
    play (live m) [inspect] s (written p c b y) readback =
      (do let z ← call m y (written p c b y)
          conclude readback (trace b y (z.1.1,z.2.1),z.2.2)) := by
  simp only [play,Session.Queries.run,inspect_law,live,project,call_law,bind_map_left,pure_bind,bind_assoc]
  rfl

theorem refused_read (m p c b : Bool) (s : Memory) :
    play (live m) [inspect] s (written p c b false) readback =ᵈ
      (pure (trace b false (none,none),false) : ProbComp (Trace × Bool)) := by
  rw [turn_law]
  refine ((refused m p c b false).bind_left _).trans ?_
  simp only [pure_bind,conclude,readback,trace,Bool.false_eq_true,ite_false,
    ask,simulateQ_spec_query,roImpl]
  rw [Derived.roStep_run_cached _ _ (v := false) (by exact Function.update_self _ _ _),map_pure]

theorem released_read (m p c b : Bool) (s : Memory) :
    play (live m) [inspect] s (written p c b true) readback = (do
      let r ← $ᵗ Bool
      let a ← $ᵗ Bool
      pure (trace b true (some (expand (pack (masked m r) c p b true)),some a),a)) := by
  rw [turn_law]
  simp only [call,fresh_audit,bind_assoc,bind_map_left,conclude,readback,trace,
    ite_true,ask,simulateQ_spec_query,roImpl]
  refine bind_congr fun _ => bind_congr fun a => ?_
  rw [Derived.roStep_run_cached _ _ (v := a) (Function.update_self ..),map_pure]

def beginCall : Turn Memory Key Bool Bool ReplyView where
  ask s := pure (false,s)
  queries := 0
  bound _ := isQueryBoundP_pure _ _ 0
  observe s _ _ := s

def prepend (s : Memory) (z : Output) (next : Trace × Bool) : Trace × Bool :=
  (((false,s,z.1.1,z.2.1) :: next.1.1,next.1.2),next.2)

theorem both (m p : Bool) (s : Memory) :
    play (live m) [beginCall,inspect] s (start p) readback =
      (do let z ← call m false (start p)
          prepend s z <$> play (live m) [inspect] s z.2.2 readback) := by
  rw [play,Session.Queries.run]
  simp only [beginCall,simulateQ_pure,StateT.run_pure,pure_bind,live,project,call_law,
    bind_map_left,bind_assoc,play,map_bind]
  refine bind_congr fun z => bind_congr fun next => ?_
  simp only [conclude,readback,Functor.map_map]
  rfl

/-- All rounds, including this observer and its final read, have exactly
the public simulation law. -/
theorem query_session {S T : Type} (m : Bool) (turns : List (Turn S Key Bool Bool ReplyView))
    (s : S) (σ : Table) (test : Test S Key Bool Bool ReplyView T) :
    play (live m) turns s σ test =ᵈ
      play (project announcement (sample plan sampler)) turns s σ test := by
  rw [play,play,live,run_law,run_law]
  exact ((session m _ s σ).map (hide announcement)).bind_left _

end Socket.Credential.OrderedProbe.Reader
