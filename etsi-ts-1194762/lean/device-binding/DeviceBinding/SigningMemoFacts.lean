-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningMemo

namespace DeviceBinding.Signing
open OracleComp OracleSpec

variable {F Msg Out : Type} [DecidableEq Msg]

private theorem memoSigning_coins (n : Nat) (st : CallState F Msg) :
    (memoSigningImpl (.inl n)).run st = (fun coin => (coin,st)) <$>
      (liftM ((SigningSpec F Msg).query (.inl n)) : OracleComp (SigningSpec F Msg) (Fin (n+1))) := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- Every saved reply, including a refusal, is stable across a replay pass. -/
theorem signingPass_extends (P : OracleComp (SigningSpec F Msg) Out) (c : SigningCache F Msg)
    (out : Out × SigningCache F Msg) (h : out ∈ support (signingPass P c)) :
    ∀ k v, c k = some v → out.2 k = some v := by
  rw [signingPass, support_map] at h
  obtain ⟨z, hz, rfl⟩ := h
  have invariant := OracleComp.simulateQ_run_preserves_inv_of_query memoSigningImpl
    (fun st : CallState F Msg => ∀ k v, c k = some v → st.2 k = some v)
    (fun t st hs row hr => by
      obtain ⟨j, cache⟩ := st
      cases t with
      | inl n =>
        rw [memoSigning_coins, support_map] at hr
        obtain ⟨_, _, rfl⟩ := hr
        exact hs
      | inr m =>
        cases h0 : cache (j,m) with
        | some v =>
          rw [memoSigning_hit _ _ _ _ h0, support_pure, Set.mem_singleton_iff] at hr
          subst row
          exact hs
        | none =>
          rw [memoSigning_miss _ _ _ h0] at hr
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨_, _, rfl⟩ := hr
          intro k v hkv
          have hne : k ≠ (j,m) := by
            intro eq
            have := hs k v hkv
            simp_all
          exact (Function.update_of_ne hne ..).trans (hs _ _ hkv))
    P (0,c) (fun _ _ h0 => h0) z hz
  exact invariant

variable {Point : Type} [Field F] [AddCommGroup Point] [Module F Point] [Fintype F]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)

/-- Every cached successful reply came from the live oracle and occurs in its global log. -/
def CacheLogged (c : SigningCache F Msg) (log : Log F Msg) : Prop :=
  ∀ j msg sig, c (j,msg) = some (some sig) → (msg,sig) ∈ log

private theorem cached_step_logged (t : (SigningSpec F Msg).Domain) (st : CallState F Msg)
    (log : Log F Msg) (hlog : CacheLogged st.2 log)
    (row : ((SigningSpec F Msg).Range t × CallState F Msg) × Log F Msg)
    (hr : row ∈ support ((simulateQ (signingImpl xModOrder G hash d)
      ((memoSigningImpl t).run st)).run log)) : CacheLogged row.1.2.2 row.2 := by
  obtain ⟨j, c⟩ := st
  cases t with
  | inl n =>
    rw [memoSigning_coins, simulateQ_map, StateT.run_map, simulateQ_spec_query, signingCoins_run,
      Functor.map_map, support_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact hlog
  | inr m =>
    cases h0 : c (j,m) with
    | some v =>
      rw [memoSigning_hit _ _ _ v h0] at hr
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst row
      exact hlog
    | none =>
      rw [memoSigning_miss _ _ _ h0] at hr
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
        StateT.run_pure, signingRequest_run, support_bind, support_map,
        Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, ⟨v, _, rfl⟩, rfl⟩ := hr
      intro i msg sig h
      change Function.update c (j,m) (some v) (i,msg) = some (some sig) at h
      by_cases he : (i,msg) = (j,m)
      · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
        simp at h
        subst v
        simp
      · rw [Function.update_of_ne he] at h
        have prior := hlog i msg sig h
        cases v with
        | none => exact prior
        | some v => exact List.mem_append_left _ prior

/-- After an arbitrary adaptive replay, every saved signature still has a witness in the
one actual signing log, which also includes replies issued exclusively on earlier forks. -/
theorem signingPass_logged (P : OracleComp (SigningSpec F Msg) Out)
    (c : SigningCache F Msg) (log : Log F Msg) (hlog : CacheLogged c log)
    (out : (Out × SigningCache F Msg) × Log F Msg)
    (h : out ∈ support ((simulateQ (signingImpl xModOrder G hash d) (signingPass P c)).run log)) :
    CacheLogged out.1.2 out.2 := by
  have run : ∀ (pc : OracleComp (SigningSpec F Msg) Out) (st : CallState F Msg) (l : Log F Msg),
      CacheLogged st.2 l → ∀ z ∈ support ((simulateQ (signingImpl xModOrder G hash d)
        ((simulateQ memoSigningImpl pc).run st)).run l), CacheLogged z.1.2.2 z.2 := by
    intro pc
    induction pc using OracleComp.inductionOn with
    | pure o =>
      intro st l hl z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact hl
    | query_bind t next ih =>
      intro st l hl z hz
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
        Set.mem_iUnion, exists_prop] at hz
      obtain ⟨row, hr, hz⟩ := hz
      exact ih row.1.1 row.1.2 row.2 (cached_step_logged xModOrder G hash d t st l hl row hr) z hz
  simp only [signingPass, simulateQ_map, StateT.run_map, support_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  exact run P (0,c) log hlog z hz

end DeviceBinding.Signing
