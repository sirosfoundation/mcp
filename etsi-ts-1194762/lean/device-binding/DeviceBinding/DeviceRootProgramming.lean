-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Stat

/-! # Lazy root lookup and programming a prepared candidate list

A candidate has a root address and a response check determined by its already
prepared coins. Root answers are read only until the first passing candidate.
A pre-sampled tape with fresh replies agrees with the lazy cache away from
prior address hits and repeated candidate addresses.
-/

namespace DeviceBinding.RootProgramming

open OracleComp OracleSpec ENNReal MeasureTheory

/-- The selected candidate can depend on the exact answer returned at its root. -/
structure Candidate (Key Answer Proof : Type) where
  key : Key
  respond : Answer → Option Proof

/-- The cache and all entered keys and answers, including failed candidates. -/
structure Result (Key Answer Proof : Type) where
  cache : Socket.Cache Key Answer
  entered : List (Key × Answer)
  selected : Option Proof

variable {Key Answer Proof : Type} [DecidableEq Key]

/-- Append the just visited candidate in front of the continuation trace. -/
def extend (c : Candidate Key Answer Proof) (a : Answer) (out : Result Key Answer Proof) :
    Result Key Answer Proof := { out with entered := (c.key, a) :: out.entered }

/-- Evaluate candidates with a pre-sampled tape. The lazy version reuses
cached replies. The programming version uses every visited tape cell. -/
def drive (reuse : Bool) : List (Candidate Key Answer Proof) → List Answer →
    Socket.Cache Key Answer → Result Key Answer Proof
  | c :: tail, fresh :: more, cache =>
    let answer := if reuse then (cache c.key).getD fresh else fresh
    let cache' := Function.update cache c.key (some answer)
    match c.respond answer with
    | none => extend c answer (drive reuse tail more cache')
    | some out => ⟨cache', [(c.key, answer)], some out⟩
  | _, _, cache => ⟨cache, [], none⟩

/-- Actual lazy execution. A fresh oracle reply is drawn only when the
candidate is reached and its address was absent. -/
noncomputable def lazy [SampleableType Answer] : List (Candidate Key Answer Proof) →
    Socket.Cache Key Answer → ProbComp (Result Key Answer Proof)
  | [], cache => pure ⟨cache, [], none⟩
  | c :: tail, cache => do
    let answer ← match cache c.key with
      | none => $ᵗ Answer
      | some a => pure a
    let cache' := Function.update cache c.key (some answer)
    match c.respond answer with
    | none => extend c answer <$> lazy tail cache'
    | some out => pure ⟨cache', [(c.key, answer)], some out⟩

private theorem lazy_cons {Key Answer Proof : Type} [DecidableEq Key] [SampleableType Answer]
    (c : Candidate Key Answer Proof) (tail : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) : lazy (c :: tail) cache = (do
      let a ← (match cache c.key with | none => $ᵗ Answer | some a => pure a)
      let next := Function.update cache c.key (some a)
      match c.respond a with
      | none => extend c a <$> lazy tail next
      | some value => pure ⟨next, [(c.key, a)], some value⟩) := by
  rw [lazy]
  cases cache c.key <;> rfl

/-- A successful lazy execution stops at a candidate that returned the proof.
Its answer is also available at the same address in the returned cache. -/
theorem lazy_success [SampleableType Answer] (cs : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) {result : Result Key Answer Proof} {proof : Proof}
    (hr : result ∈ support (lazy cs cache)) (hp : result.selected = some proof) :
    ∃ (i : Fin cs.length) (a : Answer), i.val + 1 = result.entered.length ∧
      cs[i].respond a = some proof ∧ result.entered.getLast? = some (cs[i].key, a) ∧
      result.cache cs[i].key = some a := by
  induction cs generalizing cache result with
  | nil =>
    simp [lazy] at hr
    subst result
    cases hp
  | cons c tail ih =>
    rw [lazy_cons, mem_support_bind_iff] at hr
    obtain ⟨a, _, hr⟩ := hr
    cases h : c.respond a with
    | none =>
      rw [h, support_map] at hr
      obtain ⟨next, hn, rfl⟩ := hr
      obtain ⟨i, b, hi, hAnswer, hLast, hCache⟩ := ih _ hn hp
      have hPrefix := List.getLast?_eq_some_iff.mp hLast
      obtain ⟨xs, hx⟩ := hPrefix
      refine ⟨i.succ, b, ?_, hAnswer, ?_, hCache⟩
      · simpa only [extend, List.length_cons, Fin.val_succ] using congrArg (· + 1) hi
      · change ((c.key, a) :: next.entered).getLast? = some (tail[i].key, b)
        exact List.getLast?_eq_some_iff.mpr ⟨(c.key, a) :: xs, by rw [hx, List.cons_append]⟩
    | some value =>
      simp only [h, support_pure, Set.mem_singleton_iff] at hr
      subst result
      cases hp
      exact ⟨⟨0, by simp⟩, a, rfl, h, rfl, Function.update_self _ _ _⟩

/-- Lookups and updates at other candidate addresses preserve this cache cell. -/
theorem lazy_preserves [SampleableType Answer] (cs : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) {result : Result Key Answer Proof}
    (hr : result ∈ support (lazy cs cache)) (key : Key) (hkey : ∀ c ∈ cs, key ≠ c.key) :
    result.cache key = cache key := by
  induction cs generalizing cache result with
  | nil =>
    simp [lazy] at hr
    subst result
    rfl
  | cons c tail ih =>
    rw [lazy_cons, mem_support_bind_iff] at hr
    obtain ⟨a, _, hr⟩ := hr
    have hCell := Function.update_of_ne (hkey c (List.mem_cons_self ..)) (some a) cache
    cases h : c.respond a with
    | none =>
      rw [h, support_map] at hr
      obtain ⟨next, hn, rfl⟩ := hr
      exact (ih _ hn (fun t ht => hkey t (List.mem_cons_of_mem _ ht))).trans hCell
    | some value =>
      simp only [h, support_pure, Set.mem_singleton_iff] at hr
      subst result
      exact hCell

/-- The lazy-root law depends only on uniformity of fresh answers. Two finite
enumerators can present the same response table with different coin code. -/
theorem lazy_sampleable_irrel (s t : SampleableType Answer) (cs : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) :
    @lazy Key Answer Proof _ s cs cache =ᵈ @lazy Key Answer Proof _ t cs cache := by
  let : MeasurableSpace Answer := ⊤
  have he : (@uniformSample Answer s) =ᵈ (@uniformSample Answer t) :=
    EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel s t)
  induction cs generalizing cache with
  | nil => exact EvalDistEq.rfl
  | cons c tail ih =>
    simp only [lazy]
    cases hc : cache c.key with
    | none =>
      refine he.bind fun a => ?_
      cases hOut : c.respond a with
      | none => exact (ih _).map (extend c a)
      | some p => exact EvalDistEq.rfl
    | some a =>
      simp only [pure_bind]
      cases hOut : c.respond a with
      | none => exact (ih _).map (extend c a)
      | some p => exact EvalDistEq.rfl

/-- Draw the finite tape independently of the prepared candidate list. -/
noncomputable def tape [SampleableType Answer] (n : Nat) : ProbComp (List Answer) :=
  (List.replicate n ()).mapM fun _ => $ᵗ Answer

/-- Drawing the spare oracle coins eagerly gives the exact lazy-cache law. -/
theorem drive_true_eq_lazy [SampleableType Answer] (cs : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) : (drive true cs · cache) <$> tape cs.length =ᵈ lazy cs cache := by
  induction cs generalizing cache with
  | nil => simp [drive, lazy, tape]
  | cons c tail ih =>
    simp only [tape, List.length_cons, List.replicate_succ, List.mapM_cons, map_bind, bind_pure_comp,
      Functor.map_map, lazy]
    cases hcache : cache c.key with
    | none =>
      refine EvalDistEq.rfl.bind fun fresh => ?_
      cases hreply : c.respond fresh with
      | none =>
        simp only [drive, ite_true, hcache, Option.getD_none, hreply]
        simpa [tape, Functor.map_map] using (ih (Function.update cache c.key (some fresh))).map (extend c fresh)
      | some proof =>
        simp only [drive, ite_true, hcache, Option.getD_none, hreply]
        exact OracleComp.EvalDistEq.map_const _ _
    | some a =>
      simp only [pure_bind]
      have h : (fun fresh => (fun rest => drive true (c :: tail) (fresh :: rest) cache) <$> tape tail.length)
          = fun _ => (fun rest => drive true (c :: tail) (a :: rest) cache) <$> tape tail.length := by
        funext fresh
        simp [drive, hcache]
      change (($ᵗ Answer) >>= fun fresh =>
        (fun rest => drive true (c :: tail) (fresh :: rest) cache) <$> tape tail.length) =ᵈ _
      rw [h]
      refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
      cases hreply : c.respond a with
      | none =>
        simp only [drive, ite_true, hcache, Option.getD_some, hreply]
        simpa [tape, Functor.map_map] using (ih (Function.update cache c.key (some a))).map (extend c a)
      | some proof =>
        simp only [drive, ite_true, hcache, Option.getD_some, hreply]
        exact OracleComp.EvalDistEq.map_const _ _

/-- Off old address hits and duplicates, real re-use and fresh programming
enter exactly the same candidates, return the same proof and install the
same cache entries. -/
theorem drive_true_eq_false (cs : List (Candidate Key Answer Proof)) (ans : List Answer)
    (cache : Socket.Cache Key Answer)
    (hOld : ∀ c ∈ cs, cache c.key = none) (hDistinct : (cs.map Candidate.key).Nodup) :
    drive true cs ans cache = drive false cs ans cache := by
  induction cs generalizing ans cache with
  | nil => rfl
  | cons c tail ih =>
    cases ans with
    | nil => rfl
    | cons a rest =>
      have hHead := hOld c (List.mem_cons_self ..)
      have hn := List.nodup_cons.mp hDistinct
      have htail : ∀ t ∈ tail, Function.update cache c.key (some a) t.key = none := by
        intro t ht
        have hne : t.key ≠ c.key := fun he => hn.1 (he ▸ List.mem_map_of_mem ht)
        rw [Function.update_of_ne hne]
        exact hOld t (List.mem_cons_of_mem _ ht)
      simp only [drive, Bool.false_eq_true, ite_true, ite_false, hHead, Option.getD_none]
      cases c.respond a with
      | none => rw [ih rest _ htail hn.2]
      | some proof => rfl

/-- The state sampled before executing the candidate list. Metadata is never
read by the coupling and is available for assembling the final view. -/
structure Prepared (Key Answer Proof Meta : Type) where
  parameter : Meta
  candidates : List (Candidate Key Answer Proof)
  fresh : List Answer

/-- The two ways of using the pre-sampled tape can disagree only on an old
cache address or a duplicate among the prepared candidate addresses. -/
theorem drive_programmed_tv {Meta View : Type} [MeasurableSpace View]
    (prep : ProbComp (Prepared Key Answer Proof Meta)) (cache : Socket.Cache Key Answer)
    (view : Meta → Result Key Answer Proof → View) :
    measureETVDist
      ((fun p => view p.parameter (drive true p.candidates p.fresh cache)) <$> prep)
      ((fun p => view p.parameter (drive false p.candidates p.fresh cache)) <$> prep) ≤
    Pr{let p ← prep}[(∃ c ∈ p.candidates, (cache c.key).isSome) ∨
      ¬ (p.candidates.map Candidate.key).Nodup] := by
  let : MeasurableSpace (Prepared Key Answer Proof Meta) := ⊤
  let bad (p : Prepared Key Answer Proof Meta) :=
    (∃ c ∈ p.candidates, (cache c.key).isSome) ∨ ¬ (p.candidates.map Candidate.key).Nodup
  have h := measureETVDist_map_le_map_add_prEvent_bad prep prep id
    (fun p => view p.parameter (drive true p.candidates p.fresh cache))
    (fun p => view p.parameter (drive false p.candidates p.fresh cache)) bad (by
      intro p q eq hgood
      have e : p = q := eq
      subst q
      apply congrArg (view p.parameter)
      apply drive_true_eq_false
      · intro c hc
        cases hlookup : cache c.key with
        | none => rfl
        | some a => exact (hgood (Or.inl ⟨c, hc, by simp [hlookup]⟩)).elim
      · exact Classical.not_not.mp (fun h => hgood (Or.inr h)))
  simpa only [id_map, measureETVDist_self, zero_add, bad] using h

/-- Install the raw values for all entered addresses in their original order. -/
def install (cache : Socket.Cache Key Answer) (entered : List (Key × Answer)) : Socket.Cache Key Answer :=
  entered.foldl (fun s q => Function.update s q.1 (some q.2)) cache

/-- The returned cache is precisely the initial cache extended by the visible
lookup trace. This also covers repeated entries in the actual cached run. -/
theorem drive_cache (reuse : Bool) (cs : List (Candidate Key Answer Proof)) (raw : List Answer)
    (cache : Socket.Cache Key Answer) :
    (drive reuse cs raw cache).cache = install cache (drive reuse cs raw cache).entered := by
  induction cs generalizing raw cache with
  | nil => rfl
  | cons c tail ih =>
    cases raw with
    | nil => rfl
    | cons fresh rest =>
      cases hreply : c.respond (if reuse then (cache c.key).getD fresh else fresh) with
      | none =>
        simp only [drive, hreply, extend, install, List.foldl_cons]
        exact ih rest _
      | some proof => simp [drive, hreply, install]

/-- With fresh tape cells, the recorded root calls are exactly an initial
segment of the prepared addresses paired with successive raw cells. -/
theorem drive_false_entered (cs : List (Candidate Key Answer Proof)) (raw : List Answer)
    (cache : Socket.Cache Key Answer) :
    let r := drive false cs raw cache
    r.entered = ((cs.map Candidate.key).take r.entered.length).zip raw := by
  induction cs generalizing raw cache with
  | nil => rfl
  | cons c tail ih =>
    cases raw with
    | nil => rfl
    | cons a rest =>
      simp only [drive, Bool.false_eq_true, ite_false]
      cases hreply : c.respond a with
      | some proof => simp
      | none =>
        simp only [extend, List.length_cons, List.map_cons, List.zip_cons_cons, List.take_succ_cons]
        exact congrArg ((c.key, a) :: ·) (ih rest _)

end DeviceBinding.RootProgramming
