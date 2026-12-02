-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningReplay

/-! # Replayable signing responses with one live device

The logical address of a signing call is its ordinal in the current prover
run and its message. On a new run the ordinal starts at zero while the
cache persists. A first visit makes one call to the live signer, caching
both successful signatures and failure. Later visits reuse that result.
Two requests for the same message in one original run have different
ordinals and are both forwarded. These properties hold for an arbitrary
external signing handler. Its log stays outside the replay cache. -/

namespace DeviceBinding.Signing
open OracleComp OracleSpec

variable {F Msg Out : Type} [DecidableEq Msg]

abbrev SigningCache (F Msg : Type) := Nat × Msg → Option (Option (Signature F))
abbrev CallState (F Msg : Type) := Nat × SigningCache F Msg

/-- An empty future means that the part of the cache from this ordinal onward
has no entries. This invariant holds on a first run against an empty cache. -/
def EmptyAfter (c : SigningCache F Msg) (j : Nat) : Prop :=
  ∀ i m, j ≤ i → c (i,m) = none

def memoSigningImpl : QueryImpl (SigningSpec F Msg)
    (StateT (CallState F Msg) (OracleComp (SigningSpec F Msg))) :=
  fun t => match t with
    | .inl n => fun st => do
      let x ← (SigningSpec F Msg).query (.inl n)
      pure (x, st)
    | .inr m => fun st =>
      match st.2 (st.1, m) with
      | some v => pure (v, st.1 + 1, st.2)
      | none => do
        let v ← (SigningSpec F Msg).query (.inr m)
        pure (v, st.1 + 1, Function.update st.2 (st.1,m) (some v))

/-- The signer is live only on a cache miss. The equation is at the oracle
program level, so a cache hit generates no new signing-log entry. -/
theorem memoSigning_hit (j : Nat) (m : Msg) (c : SigningCache F Msg)
    (v : Option (Signature F)) (h : c (j,m) = some v) :
    (memoSigningImpl (.inr m)).run (j,c) = pure (v,j+1,c) := by
  simp [memoSigningImpl, StateT.run, h]

theorem memoSigning_miss (j : Nat) (m : Msg) (c : SigningCache F Msg) (h : c (j,m) = none) :
    (memoSigningImpl (.inr m)).run (j,c) = (do
      let v ← (SigningSpec F Msg).query (.inr m)
      pure (v,j+1,Function.update c (j,m) (some v))) := by
  simp [memoSigningImpl, StateT.run, h]

/-- Every original call is forwarded, with exactly the original program's
observable behaviour for any signing oracle, since ordinals are never reused. -/
theorem memoSigning_first (P : OracleComp (SigningSpec F Msg) Out) :
    ∀ j (c : SigningCache F Msg), EmptyAfter c j →
    (Prod.fst <$> (simulateQ memoSigningImpl P).run (j,c)) = P := by
  induction P using OracleComp.inductionOn with
  | pure o => intro j c _; simp
  | query_bind t next ih =>
    intro j c he
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    cases t with
    | inl n =>
      simp only [memoSigningImpl, StateT.run, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v j c he
    | inr m =>
      rw [memoSigning_miss j m c (he j m (Nat.le_refl _))]
      simp only [bind_assoc, pure_bind]
      apply bind_congr
      intro v
      apply ih v
      intro i msg hi
      have hne : (i,msg) ≠ (j,m) := by intro h; have := congrArg Prod.fst h; simp at this; omega
      rw [Function.update_of_ne hne, he i msg (by omega)]

/-- Reset the call ordinal for a replay and keep all the cached results. -/
def signingPass (P : OracleComp (SigningSpec F Msg) Out) (c : SigningCache F Msg) :
    OracleComp (SigningSpec F Msg) (Out × SigningCache F Msg) :=
  (fun z => (z.1,z.2.2)) <$> (simulateQ memoSigningImpl P).run (0,c)

/-- An empty-cache pass calls the actual signer on every original request,
including repeated messages. -/
theorem signingPass_empty (P : OracleComp (SigningSpec F Msg) Out) :
    Prod.fst <$> signingPass P (fun _ => none) = P := by
  simpa only [signingPass, Functor.map_map] using
    memoSigning_first P 0 (fun _ => none) (fun _ _ _ => rfl)

private theorem memoSigning_step_budget (t : (SigningSpec F Msg).Domain) (st : CallState F Msg) :
    IsQueryBoundP ((memoSigningImpl t).run st) (fun q => q.isRight = true)
      (if t.isRight then 1 else 0) := by
  rcases t with n | m
  · exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · rcases st with ⟨j,c⟩
    cases h : c (j,m) with
    | none =>
      rw [memoSigning_miss _ _ _ h]
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
    | some v =>
      rw [memoSigning_hit _ _ _ v h]
      exact isQueryBoundP_pure _ _ _

/-- Dispatch to the live signer never increases a pass's signing query bound. -/
theorem signingPass_budget (P : OracleComp (SigningSpec F Msg) Out) (c : SigningCache F Msg)
    (k : Nat) (hk : IsQueryBoundP P (fun q => q.isRight = true) k) :
    IsQueryBoundP (signingPass P c) (fun q => q.isRight = true) k := by
  unfold signingPass
  rw [isQueryBoundP_map_iff]
  exact IsQueryBoundP.simulateQ_run_StateT_of_step hk memoSigning_step_budget _

end DeviceBinding.Signing
