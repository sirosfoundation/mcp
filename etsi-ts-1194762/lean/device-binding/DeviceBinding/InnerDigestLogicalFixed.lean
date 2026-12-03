-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestLogicalLazy
import DeviceBinding.SigningDigestReplay

/-! # The logical binding experiment at fixed inner digest tables

Digest requests can be resolved independently of the lazy logical binding
oracle and the blind fallback oracle. The equivalence applies to the complete
adaptive program. Its key list covers implicit signer and verifier digest
reads as soon as the program includes those reads. -/

namespace DeviceBinding.InnerDigestLogical

open OracleComp OracleSpec Socket
open Signing.Table (Spec impl prefill fixed fixedTable finiteKeys)

variable {Msg Tail Out : Type} [DecidableEq Msg] [DecidableEq Tail]

abbrev BindingState (Msg Tail : Type) :=
  Cache BindingDigest Msg × Cache (BindingDigest × Tail) BindingDigest × Cache (Msg × Tail) BindingDigest

private def attach (st : BindingState Msg Tail) (c : Cache Msg BindingDigest) : LogicalState Msg Tail :=
  ⟨st.1, st.2.1, c, st.2.2⟩

private def detach (st : LogicalState Msg Tail) : BindingState Msg Tail := ⟨st.owners, st.blind, st.roots⟩

/-- Expose each inner digest request as a table call. Logical binding roots
and blind prequeries use separate lazy caches. -/
noncomputable def openDigest :
    QueryImpl (InnerSpec Msg Tail) (StateT (BindingState Msg Tail) (OracleComp (Spec Msg BindingDigest)))
  | .inl (.inl n) => StateT.lift ((Spec Msg BindingDigest).query (.inl n))
  | .inl (.inr msg) => fun st => do
      let digest ← (Spec Msg BindingDigest).query (.inr msg)
      pure (digest, Function.update st.1 digest (some msg), st.2)
  | .inr key => fun st => match st.1 key.1 with
      | some msg => liftComp ((fun z => (z.1, st.1, st.2.1, z.2)) <$> (roStep (msg, key.2)).run st.2.2) _
      | none => liftComp ((fun z => (z.1, st.1, z.2, st.2.2)) <$> (roStep key).run st.2.1) _

private theorem privateCoins {A : Type} (P : ProbComp A) (c : Cache Msg BindingDigest) :
    (simulateQ (impl (fun _ => $ᵗ BindingDigest)) (liftComp P (Spec Msg BindingDigest))).run c =
      (fun a => (a, c)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (impl (fun _ => $ᵗ BindingDigest))
      (liftM ((Spec Msg BindingDigest).query (.inl n)))).run c >>= _ = _
    rw [simulateQ_spec_query]
    simp only [impl, StateT.run_lift, bind_assoc, pure_bind]
    exact bind_congr ih

private theorem open_step (t : (InnerSpec Msg Tail).Domain) (st : BindingState Msg Tail) (c : Cache Msg BindingDigest) :
    (simulateQ (impl (fun _ => $ᵗ BindingDigest)) ((openDigest t).run st)).run c =
      (fun z => ((z.1, detach z.2), z.2.digests)) <$> (logical t).run (attach st c) := by
  rcases t with (n | m) | ⟨d, i⟩
  · simp [openDigest, logical, impl, StateT.run_lift, attach, detach]
  · change (simulateQ (impl (fun _ => $ᵗ BindingDigest))
      ((liftM ((Spec Msg BindingDigest).query (.inr m)) : OracleComp (Spec Msg BindingDigest) BindingDigest) >>= fun digest =>
        pure (digest, Function.update st.1 digest (some m), st.2))).run c = _
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    change _ = (fun z => ((z.1, detach z.2), z.2.digests)) <$> ((roStep m).run c >>= fun z =>
      pure (z.1, ⟨Function.update st.1 z.1 (some m), st.2.1, z.2, st.2.2⟩))
    have read : ((impl (fun _ => $ᵗ BindingDigest)) (.inr m)).run c = (roStep m).run c := by
      cases hc : c m with
      | none =>
        rw [roStep_run_fresh _ _ hc]
        simp only [impl, StateT.run, hc]
        rfl
      | some digest =>
        rw [Socket.Derived.roStep_run_cached _ _ hc]
        simp only [impl, StateT.run, hc]
    rw [read, map_bind]
    exact bind_congr fun z => rfl
  · change (simulateQ (impl (fun _ => $ᵗ BindingDigest)) (match st.1 d with
      | some m => liftComp ((fun z => (z.1, st.1, st.2.1, z.2)) <$> (roStep (m, i)).run st.2.2) _
      | none => liftComp ((fun z => (z.1, st.1, z.2, st.2.2)) <$> (roStep (d, i)).run st.2.1) _)).run c =
        (fun z => ((z.1, detach z.2), z.2.digests)) <$> (match st.1 d with
          | some m => (roStep (m, i)).run st.2.2 >>= fun z => pure (z.1, ⟨st.1, st.2.1, c, z.2⟩)
          | none => (roStep (d, i)).run st.2.1 >>= fun z => pure (z.1, ⟨st.1, z.2, c, st.2.2⟩))
    cases ho : st.1 d <;> simp only [privateCoins, map_bind, map_pure, Functor.map_map, detach] <;> rw [map_eq_bind_pure_comp] <;> rfl

/-- Keep the output of the logical experiment and expose its message digest
reads to one cache. The commitment and blind caches remain local. -/
noncomputable def withDigest (P : OracleComp (InnerSpec Msg Tail) Out) : OracleComp (Spec Msg BindingDigest) Out :=
  Prod.fst <$> (simulateQ openDigest P).run (fun _ => none, fun _ => none, fun _ => none)

private noncomputable def jointImpl : QueryImpl (InnerSpec Msg Tail)
    (StateT (BindingState Msg Tail × Cache Msg BindingDigest) ProbComp) :=
  fun t st => (fun r => (r.1, detach r.2, r.2.digests)) <$> (logical t).run (attach st.1 st.2)

private theorem joint_compose (t : (InnerSpec Msg Tail).Domain) (st : BindingState Msg Tail) (c : Cache Msg BindingDigest) :
    (simulateQ (impl (fun _ => $ᵗ BindingDigest)) ((openDigest t).run st)).run c =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (jointImpl t).run (st, c) := by
  rw [open_step]
  change _ = _ <$> (_ <$> _)
  rw [Functor.map_map]

private theorem joint_project (t : (InnerSpec Msg Tail).Domain) (s : BindingState Msg Tail × Cache Msg BindingDigest) :
    Prod.map id (fun st => attach st.1 st.2) <$> (jointImpl t).run s = (logical t).run (attach s.1 s.2) := by
  change _ <$> (_ <$> _) = _
  rw [Functor.map_map]
  exact id_map _

theorem withDigest_run (P : OracleComp (InnerSpec Msg Tail) Out) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (withDigest P) (fun _ => none) =
      Prod.fst <$> (simulateQ logical P).run LogicalState.empty := by
  unfold withDigest Signing.Table.run
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  rw [simulateQ_StateT_StateT_compose openDigest (impl (fun _ => $ᵗ BindingDigest)) jointImpl joint_compose,
    Functor.map_map]
  have he := map_run_simulateQ_eq_of_query_map_eq jointImpl logical (fun st => attach st.1 st.2)
    joint_project P ((fun _ => none, fun _ => none, fun _ => none), fun _ => none)
  have h := congrArg (fun r => Prod.fst <$> r) he
  simpa only [Functor.map_map, Prod.map, id_eq, attach, LogicalState.empty] using h

/-- The logical experiment can sample all its reachable message-digest cells
before starting, with its binding and blind caches still initialized lazily. -/
theorem logical_fixed (P : OracleComp (InnerSpec Msg Tail) Out) :
    ∃ keys : List Msg,
      (Prod.fst <$> (simulateQ logical P).run LogicalState.empty) =ᵈ
        (prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none) >>= fun c =>
          simulateQ (fixed (fun msg => (c msg).getD 0)) (withDigest P)) := by
  obtain ⟨keys, hkeys⟩ := finiteKeys (withDigest P)
  refine ⟨keys, ?_⟩
  rw [← withDigest_run]
  exact (fixedTable (fun _ => $ᵗ BindingDigest) (withDigest P) keys 0 hkeys).symm

/-- Resolve all message digests from the fixed table. Logical and blind
binding calls retain their respective lazy caches. -/
noncomputable def fixedDigest (digests : Msg → BindingDigest) :
    QueryImpl (InnerSpec Msg Tail) (StateT (BindingState Msg Tail) ProbComp) :=
  fun t st => simulateQ (fixed digests) ((openDigest t).run st)

omit [DecidableEq Tail] [DecidableEq Msg] in
theorem fixedTable_coins {A : Type} (digests : Msg → BindingDigest) (P : ProbComp A) :
    simulateQ (fixed digests) (liftComp P (Spec Msg BindingDigest)) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind]
    change simulateQ (fixed digests) (liftM ((Spec Msg BindingDigest).query (.inl n))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

theorem fixedDigest_inner (digests : Msg → BindingDigest) (m : Msg) (st : BindingState Msg Tail) :
    (fixedDigest digests (.inl (.inr m))).run st =
      pure (digests m, Function.update st.1 (digests m) (some m), st.2) := by
  change simulateQ (fixed digests) (liftM ((Spec Msg BindingDigest).query (.inr m)) >>= fun d =>
      pure (d, Function.update st.1 d (some m), st.2)) = _
  simp [Signing.Table.fixed]

theorem fixedDigest_coin (digests : Msg → BindingDigest) (n : Nat) (st : BindingState Msg Tail) :
    (fixedDigest digests (.inl (.inl n))).run st = (fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  rw [map_eq_bind_pure_comp]
  rfl

theorem fixedDigest_coins {A : Type} (digests : Msg → BindingDigest) (P : ProbComp A)
    (st : BindingState Msg Tail) :
    (simulateQ (fixedDigest digests) (liftComp P (InnerSpec Msg Tail))).run st = (fun a => (a, st)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (fixedDigest digests) (liftM ((InnerSpec Msg Tail).query (.inl (.inl n))))).run st >>= _ = _
    rw [simulateQ_spec_query, fixedDigest_coin digests n st]
    change (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= (fun a =>
      (simulateQ (fixedDigest digests) (liftComp (next a) (InnerSpec Msg Tail))).run st) = _
    exact bind_congr ih

theorem fixedDigest_owned (digests : Msg → BindingDigest) (k : BindingDigest × Tail) (m : Msg)
    (st : BindingState Msg Tail) (h : st.1 k.1 = some m) :
    (fixedDigest digests (.inr k)).run st =
      (fun z => (z.1, st.1, st.2.1, z.2)) <$> (roStep (m, k.2)).run st.2.2 := by
  change simulateQ (fixed digests) (match st.1 k.1 with | some _ => _ | none => _) = _
  rw [h, fixedTable_coins]

theorem fixedDigest_blind (digests : Msg → BindingDigest) (k : BindingDigest × Tail)
    (st : BindingState Msg Tail) (h : st.1 k.1 = none) :
    (fixedDigest digests (.inr k)).run st =
      (fun z => (z.1, st.1, z.2, st.2.2)) <$> (roStep k).run st.2.1 := by
  change simulateQ (fixed digests) (match st.1 k.1 with | some _ => _ | none => _) = _
  rw [h, fixedTable_coins]

/-- Fixing the open inner table and running the fixed-table handler are the
same logical experiment for an arbitrary signed and verified program. -/
theorem withDigest_fixedRun (digests : Msg → BindingDigest) (P : OracleComp (InnerSpec Msg Tail) Out) :
    simulateQ (fixed digests) (withDigest P) =
      Prod.fst <$> (simulateQ (fixedDigest digests) P).run (fun _ => none, fun _ => none, fun _ => none) := by
  rw [withDigest, simulateQ_map]
  rw [simulateQ_StateT_compose openDigest (fixed digests) (fixedDigest digests) (fun _ _ => rfl)]

/-- The private setup distribution leaves the shared digest cache empty
until the first inner query, and does not change a pre-existing cache. -/
theorem runCoinsBind {A B : Type} (P : ProbComp A) (next : A → OracleComp (Spec Msg BindingDigest) B)
    (c : Cache Msg BindingDigest) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (liftComp P (Spec Msg BindingDigest) >>= next) c =
      P >>= fun a => Signing.Table.run (fun _ => $ᵗ BindingDigest) (next a) c := by
  unfold Signing.Table.run
  simp only [simulateQ_bind, StateT.run_bind, privateCoins, bind_map_left, map_bind]

end DeviceBinding.InnerDigestLogical
