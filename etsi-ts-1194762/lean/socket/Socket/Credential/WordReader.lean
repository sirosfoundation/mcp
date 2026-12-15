-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import Socket.Proofs.Derived.Proj
import Socket.Proofs.Unforge.Step1

/-! # Reusing a complete tuple of answers at the verifier

The support argument generalizes the mixed decoration reader to
arbitrary challenge and address types. Repeated addresses are allowed. -/

namespace Socket.Credential.WordReader
open Star OracleComp OracleSpec
variable {H R : Type}

def ask (x : H) : OracleComp (ProverSpec H R) R :=
  liftM ((ProverSpec H R).query (.inr x))

def collect {m : ℕ} (keys : Fin m → H) : OracleComp (ProverSpec H R) (Fin m → R) :=
  seqFin fun i => ask (keys i)

theorem calls {m : ℕ} (keys : Fin m → H) :
    IsQueryBoundP (collect (R := R) keys) (· matches .inr _) m := by
  induction m with
  | zero => exact isQueryBoundP_pure _ _ 0
  | succ m ih =>
    simp only [collect,seqFin,ask,isQueryBoundP_query_bind_iff]
    refine ⟨by simp,fun _ => ?_⟩
    simpa [collect,ask] using ih (fun i => keys i.succ)

variable [DecidableEq H] [SampleableType R]

theorem steps {m : ℕ} (keys : Fin m → H) :
    simulateQ roImpl (collect (R := R) keys) = seqFin (fun i => roStep (keys i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [collect,seqFin,ask,simulateQ_bind,simulateQ_spec_query,roImpl,simulateQ_pure] at ih ⊢
    apply bind_congr
    intro x
    rw [← ih]

private theorem step_support (key : H)
    (c : Cache H R)
    {z : (R) × Cache H R}
    (hz : z ∈ support ((Socket.roStep key).run c)) :
    z.2 key = some z.1 ∧ ∀ k a, c k = some a → z.2 k = some a := by
  cases hc : c key with
  | none =>
      rw [Socket.roStep_run_fresh _ _ hc, support_map] at hz
      obtain ⟨a, _, rfl⟩ := hz
      refine ⟨Function.update_self _ _ _, fun k v hv => ?_⟩
      have hn : k ≠ key := fun he => by simp [he, hc] at hv
      change Function.update c key (some a) k = some v
      rw [Function.update_of_ne hn]
      exact hv
  | some a =>
      rw [Socket.Derived.roStep_run_cached _ _ hc, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hc, fun _ _ h => h⟩

private theorem collect_run_succ {n : Nat} (keys : Fin (n + 1) → H)
    (c : Cache H R) :
    (simulateQ Socket.roImpl (collect keys)).run c = (do
      let a ← (Socket.roStep (keys 0)).run c
      let rest ← (simulateQ Socket.roImpl (collect (fun i => keys i.succ))).run a.2
      pure (Fin.cons a.1 rest.1, rest.2)) := by
  simp only [collect, Star.seqFin, ask, simulateQ_bind, simulateQ_spec_query,
    Socket.roImpl, StateT.run_bind, simulateQ_pure, StateT.run_pure]

/-- Every stored decoration is present in the final cache, including on repeated addresses.
    Earlier cache entries are preserved. -/
theorem collect_run_support : ∀ {n : Nat} (keys : Fin n → H)
    (c : Cache H R)
    {z : (Fin n → R) × Cache H R},
    z ∈ support ((simulateQ Socket.roImpl (collect keys)).run c) →
      (∀ i, z.2 (keys i) = some (z.1 i)) ∧ ∀ k a, c k = some a → z.2 k = some a
  | 0, _, c, z, hz => by
      simp only [collect, Star.seqFin, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst z
      exact ⟨fun i => Fin.elim0 i, fun _ _ h => h⟩
  | n + 1, keys, c, z, hz => by
      rw [collect_run_succ, mem_support_bind_iff] at hz
      obtain ⟨a, ha, hz⟩ := hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨rest, hrest, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      have hs := step_support (keys 0) c ha
      have ht := collect_run_support (fun i => keys i.succ) a.2 hrest
      refine ⟨fun i => Fin.cases ?_ (fun i => ?_) i, fun k v hv => ht.2 k v (hs.2 k v hv)⟩
      · exact ht.2 _ _ hs.1
      · exact ht.1 i

/-- Once decorations are cached, ordinary verification rereads the same answers without a draw. -/
theorem collect_run_cached : ∀ {n : Nat} (keys : Fin n → H)
    (c : Cache H R) (a : Fin n → R),
    (∀ i, c (keys i) = some (a i)) →
      (simulateQ Socket.roImpl (collect keys)).run c = pure (a, c)
  | 0, _, _, a, _ => by
      have ha : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
      simp only [ha, collect, Star.seqFin, simulateQ_pure, StateT.run_pure]
  | n + 1, keys, c, a, hc => by
      rw [collect_run_succ, Socket.Derived.roStep_run_cached _ _ (hc 0), pure_bind]
      rw [collect_run_cached (fun i => keys i.succ) c (fun i => a i.succ) (fun i => hc i.succ),
        pure_bind]
      congr 2
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl


theorem respond_law {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out : Type}
    (S : StarSetting m Stmt Proof Commit H R Out) (σ : Cache H R)
    (keys : Fin m → H) (respond : (Fin m → R) → Out)
    (read : ∀ a i, S.hashOf i (respond a) = keys i) :
    game2 S σ (do let a ← collect keys; pure (respond a)) =
      (do let z ← (simulateQ roImpl (collect keys)).run σ; pure (respond z.1,z.1)) := by
  simp only [game2,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,bind_assoc,pure_bind]
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨a,c⟩ ha
  have hc := (collect_run_support keys σ ha).1
  simp only [read]
  rw [← steps keys, collect_run_cached keys c a hc,pure_bind]

end Socket.Credential.WordReader
