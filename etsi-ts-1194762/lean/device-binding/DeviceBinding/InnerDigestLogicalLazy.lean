-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestLogical

/-! # Pointwise logical binding queries

The logical root is sampled at `(message, tail)` once a message owns the raw
digest. The outer query's unowned case retains the independent blind cache.
Sampling a whole logical row when its message is read is equivalent to lazy
pointwise sampling when an owned raw binding address is actually queried.
-/

namespace DeviceBinding.InnerDigestLogical

open OracleComp OracleSpec ENNReal Socket Socket.Derived

variable {Msg Tail Out : Type} [DecidableEq Msg] [DecidableEq Tail]

structure LogicalState (Msg Tail : Type) where
  owners : Cache BindingDigest Msg
  blind : Cache (BindingDigest × Tail) BindingDigest
  digests : Cache Msg BindingDigest
  roots : Cache (Msg × Tail) BindingDigest

def LogicalState.empty : LogicalState Msg Tail := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

private def remember (st : LogicalState Msg Tail) (msg : Msg) (z : BindingDigest × Cache Msg BindingDigest) :
    LogicalState Msg Tail :=
  { st with owners := Function.update st.owners z.1 (some msg), digests := z.2 }

private def prefillRow (st : LogicalState Msg Tail) (msg : Msg) (row : Row Tail) : LogicalState Msg Tail :=
  { st with roots := Socket.Derived.fill st.roots msg row }

private def updateRoot (st : LogicalState Msg Tail) (key : Msg × Tail) (digest : BindingDigest) :
    LogicalState Msg Tail :=
  { st with roots := Function.update st.roots key (some digest) }

/-- The pointwise logical-root handler. An inner query samples only the digest. -/
noncomputable def logical : QueryImpl (InnerSpec Msg Tail) (StateT (LogicalState Msg Tail) ProbComp)
  | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
  | .inl (.inr msg) => fun st => do
      let z ← (roStep msg).run st.digests
      pure (z.1, remember st msg z)
  | .inr key => fun st => match st.owners key.1 with
      | some msg => do
        let z ← (roStep (msg, key.2)).run st.roots
        pure (z.1, {st with roots := z.2})
      | none => do
        let z ← (roStep key).run st.blind
        pure (z.1, {st with blind := z.2})

private theorem logicalCoin (n : Nat) (st : LogicalState Msg Tail) :
    (logical (.inl (.inl n))).run st = liftM (unifSpec.query n) >>= fun a => pure (a, st) := rfl

private theorem logicalInner (msg : Msg) (st : LogicalState Msg Tail) :
    (logical (.inl (.inr msg))).run st = (roStep msg).run st.digests >>= fun z => pure (z.1, remember st msg z) := rfl

private theorem logicalBlind (key : BindingDigest × Tail) (st : LogicalState Msg Tail)
    (h : st.owners key.1 = none) :
    (logical (.inr key)).run st = (roStep key).run st.blind >>= fun z => pure (z.1, {st with blind := z.2}) := by
  change (match st.owners key.1 with | some _ => _ | none => _) = _
  rw [h]

private theorem logicalOwned (key : BindingDigest × Tail) (st : LogicalState Msg Tail)
    (msg : Msg) (h : st.owners key.1 = some msg) :
    (logical (.inr key)).run st = (roStep (msg, key.2)).run st.roots >>= fun z => pure (z.1, {st with roots := z.2}) := by
  change (match st.owners key.1 with | some _ => _ | none => _) = _
  rw [h]

/-- Precompute one message's pointwise replies or draw them on first lookup.
All raw outer calls consult the same last-reader ownership and fallback rules. -/
theorem deferRow [Fintype Tail] (msg : Msg) (P : OracleComp (InnerSpec Msg Tail) Out)
    (st : LogicalState Msg Tail) :
    (($ᵗ Row Tail) >>= fun row => Prod.fst <$> (simulateQ logical P).run (prefillRow st msg row)) =ᵈ
      (Prod.fst <$> (simulateQ logical P).run st) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure out =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.bind_const _ _
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with (n | m) | ⟨digest, i⟩
    · simp only [logicalCoin, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun a => ih a st
    · simp only [logicalInner, prefillRow, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 (remember st m z)
    · cases own : st.owners digest with
      | none =>
        have hFill (row : Row Tail) := logicalBlind (digest, i) (prefillRow st msg row) (own)
        simp only [logicalBlind (digest, i) st own, hFill, bind_assoc, pure_bind]
        refine (EvalDistEq.bind_bind_swap ($ᵗ Row Tail) ((roStep (digest, i)).run st.blind)
          (fun row z => Prod.fst <$> (simulateQ logical (next z.1)).run (prefillRow {st with blind := z.2} msg row))).trans ?_
        exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 {st with blind := z.2}
      | some m =>
        have hFill (row : Row Tail) := logicalOwned (digest, i) (prefillRow st msg row) m (own)
        simp only [logicalOwned (digest, i) st m own, hFill, bind_assoc, pure_bind]
        simp only [prefillRow]
        cases hc : st.roots (m, i) with
        | some v =>
          simp only [roStep_run_cached _ _ hc, roStep_run_cached _ _ (fill_of_some hc), pure_bind]
          exact ih v st
        | none =>
          by_cases hm : m = msg
          · subst m
            simp only [roStep_run_cached _ _ (fill_self (d := _) hc), roStep_run_fresh _ _ hc,
              pure_bind, bind_map_left]
            have fold (v : BindingDigest) := (ih v (updateRoot st (msg, i) v)).symm
            simp only [updateRoot, prefillRow, fill_update_self i _ hc] at fold
            refine EvalDistEq.trans ?_ (EvalDistEq.bind EvalDistEq.rfl fun v => (fold v).symm)
            have split := EvalDistEq.bind (coord_split (SubI := BindingDigest) i)
              (f := fun z => Prod.fst <$> (simulateQ logical (next z.2)).run (prefillRow st msg z.1))
              (g := fun z => Prod.fst <$> (simulateQ logical (next z.2)).run (prefillRow st msg z.1))
              fun _ => EvalDistEq.rfl
            simpa only [prefillRow, bind_assoc, pure_bind] using split.symm
          · have hc' (row : Row Tail) : fill st.roots msg row (m, i) = none := by
              rw [fill_of_ne hm, hc]
            simp only [roStep_run_fresh _ _ (hc' _), roStep_run_fresh _ _ hc, bind_map_left,
              fill_update_ne m i]
            refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
            exact EvalDistEq.bind EvalDistEq.rfl fun v => ih v (updateRoot st (m, i) v)

/-- The same pointwise handler, with the logical row precomputed on a message
cache miss. It implements the same distribution as `logical`. -/
noncomputable def eagerLogical [Fintype Tail] :
    QueryImpl (InnerSpec Msg Tail) (StateT (LogicalState Msg Tail) ProbComp)
  | .inl (.inr msg) => fun st => match st.digests msg with
      | some digest => pure (digest, remember st msg (digest, st.digests))
      | none => do
        let digest ← $ᵗ BindingDigest
        let row ← $ᵗ Row Tail
        pure (digest, prefillRow (remember st msg (digest, Function.update st.digests msg (some digest))) msg row)
  | .inl (.inl n) => logical (.inl (.inl n))
  | .inr key => logical (.inr key)

private theorem eagerLogicalInnerCached [Fintype Tail] (msg : Msg) (st : LogicalState Msg Tail)
    (digest : BindingDigest) (h : st.digests msg = some digest) :
    (eagerLogical (.inl (.inr msg))).run st = pure (digest, remember st msg (digest, st.digests)) := by
  change (match st.digests msg with | some _ => _ | none => _) = _
  rw [h]

private theorem eagerLogicalInnerFresh [Fintype Tail] (msg : Msg) (st : LogicalState Msg Tail)
    (h : st.digests msg = none) : (eagerLogical (.inl (.inr msg))).run st = (do
      let digest ← $ᵗ BindingDigest
      let row ← $ᵗ Row Tail
      pure (digest, prefillRow (remember st msg (digest, Function.update st.digests msg (some digest))) msg row)) := by
  change (match st.digests msg with | some _ => _ | none => _) = _
  rw [h]

/-- Complete adaptive runs give the same output law when logical roots are
sampled on actual binding queries. -/
theorem eagerLogical_out [Fintype Tail] (P : OracleComp (InnerSpec Msg Tail) Out)
    (st : LogicalState Msg Tail) :
    (Prod.fst <$> (simulateQ eagerLogical P).run st) =ᵈ (Prod.fst <$> (simulateQ logical P).run st) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure out => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with (n | msg) | key
    · exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 z.2
    · cases hd : st.digests msg with
      | some digest =>
        rw [logicalInner, roStep_run_cached _ _ hd, eagerLogicalInnerCached msg st digest hd]
        simp only [pure_bind]
        exact ih digest _
      | none =>
        rw [logicalInner, roStep_run_fresh _ _ hd, eagerLogicalInnerFresh msg st hd]
        simp only [pure_bind, bind_assoc, bind_map_left]
        refine EvalDistEq.bind EvalDistEq.rfl fun digest => ?_
        refine (EvalDistEq.bind EvalDistEq.rfl fun row => ih digest _).trans ?_
        exact deferRow msg (next digest) _
    · exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 z.2

/-- Forget the whole sampled rows, retaining their answers at the individual
logical addresses and retaining raw-digest message ownership. -/
def EagerState.toLogical (s : EagerState Msg Tail) : LogicalState Msg Tail :=
  ⟨fun d => (s.owners d).map Prod.fst, s.blind, fun m => (s.tables m).map Prod.fst,
    fun key => (s.tables key.1).map (fun r => r.2 key.2)⟩

private def EagerState.Consistent (s : EagerState Msg Tail) : Prop :=
  ∀ d m r, s.owners d = some (m, r) → s.tables m = some (d, r)

private def eagerRemember (s : EagerState Msg Tail) (m : Msg) (z : Tuple Tail × Cache Msg (Tuple Tail)) :
    EagerState Msg Tail :=
  ⟨Function.update s.owners z.1.1 (some (m, z.1.2)), s.blind, z.2⟩

private theorem eagerInner (m : Msg) [Fintype Tail] (s : EagerState Msg Tail) :
    (eager (.inl (.inr m))).run s = (roStep m).run s.tables >>= fun z => pure (z.1.1, eagerRemember s m z) := rfl

private theorem mapUpdate {K A B : Type} [DecidableEq K] (f : A → B) (c : Cache K A) (key : K) (v : A) :
    (fun k => (Function.update c key (some v) k).map f) = Function.update (fun k => (c k).map f) key (some (f v)) := by
  funext k
  by_cases he : k = key <;> simp [he]

omit [DecidableEq Msg] [DecidableEq Tail] in
private theorem projectHit (s : EagerState Msg Tail) (m : Msg) (v : Tuple Tail) :
    (eagerRemember s m (v, s.tables)).toLogical = remember s.toLogical m (v.1, s.toLogical.digests) := by
  simp [eagerRemember, remember, EagerState.toLogical, mapUpdate]

omit [DecidableEq Tail] in
private theorem projectMiss (s : EagerState Msg Tail) (m : Msg) (v : Tuple Tail) (h : s.tables m = none) :
    (eagerRemember s m (v, Function.update s.tables m (some v))).toLogical =
      prefillRow (remember s.toLogical m (v.1, Function.update s.toLogical.digests m (some v.1))) m v.2 := by
  have hr : (fun key : Msg × Tail => (Function.update s.tables m (some v) key.1).map (fun r => r.2 key.2)) =
      fill s.toLogical.roots m v.2 := by
    funext key
    obtain ⟨j, i⟩ := key
    by_cases hj : j = m
    · subst j
      simp [EagerState.toLogical, fill, h]
    · cases hrow : s.tables j <;> simp [EagerState.toLogical, fill, hj, hrow]
  simp [eagerRemember, remember, prefillRow, EagerState.toLogical, mapUpdate, hr]

private theorem eager_toLogical_step [Fintype Tail] (t : (InnerSpec Msg Tail).Domain)
    (s : EagerState Msg Tail) (hs : s.Consistent) :
    Prod.map id EagerState.toLogical <$> (eager t).run s = (eagerLogical t).run s.toLogical := by
  rcases t with (n | m) | ⟨d, i⟩
  · simp [eager, eagerLogical, logical, StateT.run_lift, Prod.map]
  · rw [eagerInner]
    cases hc : s.tables m with
    | none =>
      rw [roStep_run_fresh _ _ hc, eagerLogicalInnerFresh _ _ (by simp [EagerState.toLogical, hc])]
      simp only [map_bind, map_pure, bind_map_left, Prod.map, id_eq, projectMiss _ _ _ hc]
      rw [SampleableType.uniformSample_prod_eq_bind BindingDigest (Row Tail), bind_assoc]
      apply bind_congr
      intro digest
      rw [bind_assoc]
      simp only [pure_bind]
    | some v =>
      rw [roStep_run_cached _ _ hc, eagerLogicalInnerCached _ _ v.1 (by simp [EagerState.toLogical, hc])]
      simp [Prod.map, projectHit]
  · change Prod.map id EagerState.toLogical <$> (match s.owners d with
      | some (_, row) => pure (row i, s)
      | none => (fun (z : BindingDigest × Cache (BindingDigest × Tail) BindingDigest) =>
          (z.1, {s with blind := z.2})) <$> (roStep (d, i)).run s.blind) = (logical (.inr (d, i))).run s.toLogical
    cases ho : s.owners d with
    | none =>
      rw [logicalBlind (d, i) _ (by simp [EagerState.toLogical, ho])]
      simp only [map_eq_bind_pure_comp, Function.comp_def, EagerState.toLogical, Prod.map, bind_assoc, pure_bind, id_eq]
    | some row =>
      obtain ⟨m, row⟩ := row
      have hc : s.toLogical.roots (m, i) = some (row i) := by simp [EagerState.toLogical, hs d m row ho]
      rw [logicalOwned (d, i) _ m (by simp [EagerState.toLogical, ho]), roStep_run_cached _ _ hc]
      simp [Prod.map]

omit [DecidableEq Msg] [DecidableEq Tail] in
private theorem eagerRemember_consistent (s : EagerState Msg Tail) (hs : s.Consistent)
    (m : Msg) (v : Tuple Tail) (tables : Cache Msg (Tuple Tail)) (atM : tables m = some v)
    (hExtend : ∀ j r, s.tables j = some r → tables j = some r) :
    (eagerRemember s m (v, tables)).Consistent := by
  intro d j row h
  by_cases same : d = v.1
  · have eq : (m, v.2) = (j, row) := by simpa [eagerRemember, same] using h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simpa [eagerRemember, same] using atM
  · have old : s.owners d = some (j, row) := by simpa [eagerRemember, same] using h
    exact hExtend _ _ (hs _ _ _ old)

private theorem eager_step_consistent [Fintype Tail] (t : (InnerSpec Msg Tail).Domain)
    (s : EagerState Msg Tail) (hs : s.Consistent) (z : (InnerSpec Msg Tail).Range t × EagerState Msg Tail)
    (hz : z ∈ support ((eager t).run s)) : z.2.Consistent := by
  rcases t with (n | m) | ⟨d, i⟩
  · simp only [eager, StateT.run_lift] at hz
    obtain ⟨a, _, h⟩ := (mem_support_bind_iff _ _ _).mp hz
    have he : z = (a, s) := by simpa using h
    rw [he]
    exact hs
  · rw [eagerInner] at hz
    obtain ⟨⟨v, table⟩, hTable, h⟩ := (mem_support_bind_iff _ _ _).mp hz
    have he : z = (v.1, eagerRemember s m (v, table)) := by simpa using h
    rw [he]
    cases hc : s.tables m with
    | none =>
      rw [roStep_run_fresh _ _ hc, support_map] at hTable
      obtain ⟨value, _, he⟩ := hTable
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine eagerRemember_consistent s hs m value _ (by simp) ?_
      intro j r hj
      have different : j ≠ m := by rintro rfl; simp [hc] at hj
      simp [different, hj]
    | some value =>
      rw [roStep_run_cached _ _ hc] at hTable
      have he : (v, table) = (value, s.tables) := by simpa using hTable
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact eagerRemember_consistent s hs m _ _ hc (fun _ _ h => h)
  · change z ∈ support (match s.owners d with
      | some (_, row) => pure (row i, s)
      | none => (fun (p : BindingDigest × Cache (BindingDigest × Tail) BindingDigest) =>
          (p.1, {s with blind := p.2})) <$> (roStep (d, i)).run s.blind) at hz
    cases ho : s.owners d with
    | none =>
      rw [ho, support_map] at hz
      obtain ⟨p, _, rfl⟩ := hz
      exact hs
    | some row =>
      obtain ⟨m, row⟩ := row
      rw [ho] at hz
      have he : z = (row i, s) := by simpa using hz
      rw [he]
      exact hs

private theorem eager_toLogical_run [Fintype Tail] (P : OracleComp (InnerSpec Msg Tail) Out)
    (s : EagerState Msg Tail) (hs : s.Consistent) :
    (Prod.fst <$> (simulateQ eager P).run s) =ᵈ (Prod.fst <$> (simulateQ eagerLogical P).run s.toLogical) := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_congr_of_support _ (fun z hz => ih z.1 z.2 (eager_step_consistent t s hs z hz))).trans ?_
    rw [← eager_toLogical_step t s hs, bind_map_left]
    rfl

/-- The existing per-message tuple game is exactly the lazy logical-root game.
This comparison preserves last-reader ownership, including repeated messages,
and preserves all raw digest prequeries in the fallback cache. -/
theorem logical_out [Fintype Tail] (P : OracleComp (InnerSpec Msg Tail) Out) :
    (Prod.fst <$> (simulateQ roImpl (translate P)).run (fun _ => none)) =ᵈ
      (Prod.fst <$> (simulateQ logical P).run LogicalState.empty) := by
  rw [← eager_out]
  exact (eager_toLogical_run P EagerState.empty (by simp [EagerState.Consistent, EagerState.empty])).trans
    (eagerLogical_out P LogicalState.empty)

/-- The scored signed trial after replacing outer digest routing with lazy
logical-root requests. The original signer and verifier digest are unchanged. -/
noncomputable def logicalSigned {F : Type}
    (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (InnerDigestSigning.Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (message : Out → Msg) (tail : Out → Tail) :
    ProbComp ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) :=
  Prod.fst <$> (simulateQ logical (withBinding (message ∘ Prod.fst) (tail ∘ Prod.fst)
    (InnerDigestSigning.withSigner draw P start))).run LogicalState.empty

/-- The live signed trial differs from the lazy logical-root trial by the
inner-digest loss. Logical binding roots themselves are drawn on demand. -/
theorem liveLogicalBridge [Fintype Tail] {F : Type}
    (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (InnerDigestSigning.Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (message : Out → Msg) (tail : Out → Tail) (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (fun t => InnerDigestSigning.innerCall (F := F) t = true) qMsg)
    (hb : IsQueryBoundP P (· matches .inl (.inr _)) qBinding) :
    letI : MeasurableSpace ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) := ⊤
    measureETVDist (InnerDigestSigning.original draw P start message tail) (logicalSigned draw P start message tail) ≤
      (((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest := by
  let : MeasurableSpace ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) := ⊤
  have he : InnerDigestSigning.perMessage draw P start message tail =ᵈ logicalSigned draw P start message tail :=
    logical_out _
  rw [← measureETVDist_congr EvalDistEq.rfl he]
  exact InnerDigestSigning.liveBridge draw P start message tail qMsg qBinding hm hb

end DeviceBinding.InnerDigestLogical
