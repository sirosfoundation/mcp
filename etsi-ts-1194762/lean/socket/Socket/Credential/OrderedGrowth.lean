-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedSession

/-! # Charging the real wallet and its public verifier

Each invocation has three budgets. Preparation and proving include
reads before a stop. A fresh verifier read increases future costs.
Repeated reads count against query budgets even when no new cell appears.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

structure Cost (ι : Type) where
  setup : ℕ
  wallet : ι → ℕ
  verifier : ι → ℕ

def Cost.total (c : Cost ι) (order : List ι) : ℕ :=
  c.setup + (order.map c.wallet).sum + (order.map c.verifier).sum

variable [DecidableEq H] [SampleableType R]
    (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A)

structure Limited (r : Q) (c : Cost ι) : Prop where
  prepare : IsQueryBoundP (w.prep u r) (· matches .inr _) c.setup
  roles : ∀ i ∈ p.order r, ∀ v x, IsQueryBoundP (w.prove r i v x)
    (· matches .inr _) (c.wallet i)
  check : ∀ f (a : Sigma A), a.1 ∈ p.order r →
    IsQueryBoundP ((p.check r).verify f a) (· matches .inr _) (c.verifier a.1)

omit [DecidableEq H] [SampleableType R] in
private theorem grows {t : Cache H R} {n m : ℕ} (a : CacheSize t n) (le : n ≤ m) :
    CacheSize t m := by
  obtain ⟨l,h,cover⟩ := a
  exact ⟨l,h.trans le,cover⟩

private theorem answered {X : Type} (P : Program H R X) {σ τ : Cache H R} {x : X}
    (h : (x,τ) ∈ support ((simulateQ roImpl P).run σ)) : x ∈ support P := by
  induction P using OracleComp.inductionOn generalizing σ with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    exact (by simp [h.1])
  | query_bind t next ih =>
    simp only [simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at h
    obtain ⟨⟨a,μ⟩,_,tail⟩ := h
    rw [mem_support_bind_iff]
    exact ⟨a,by simp,ih a tail⟩

private theorem finished (r : Q) (c : Cost ι) (ok : Limited p w u r c)
    (z : Private W F A H R) (n : ℕ) (size : CacheSize z.2 n)
    (order : ∀ x v, z.1 = some (x,v) → x.2.map Sigma.fst = p.order r)
    {y} (h : y ∈ support (finish (p.check r) (expose z))) :
    CacheSize y.2.2 (n + ((p.order r).map c.verifier).sum) := by
  rcases z with ⟨_ | ⟨x,v⟩,σ⟩
  · simp only [expose,Option.map_none,finish,support_pure,Set.mem_singleton_iff] at h
    subst y
    exact grows size (Nat.le_add_right _ _)
  · have eq := order x v rfl
    simp only [expose,Option.map_some,finish] at h
    split at h
    · rw [support_map] at h
      obtain ⟨t,run,rfl⟩ := h
      have lim := VerifySchedule.calls ((p.check r).verify x.1) x.2 (· matches .inr _)
        (c.verifier ∘ Sigma.fst) (fun a ha =>
          ok.check x.1 a (eq ▸ List.mem_map_of_mem ha))
      rw [← List.map_map, eq] at lim
      exact roImpl_size _ _ n σ lim size t run
    · rw [support_pure,Set.mem_singleton_iff] at h
      subst y
      exact grows size (Nat.le_add_right _ _)

theorem growth (r : Q) (c : Cost ι) (ok : Limited p w u r c)
    (σ : Cache H R) (n : ℕ) (size : CacheSize σ n)
    {y} (h : y ∈ support (held p w u r σ)) :
    CacheSize y.2 (n + c.total (p.order r)) := by
  rw [held,real_law,support_map] at h
  obtain ⟨answer,ha,rfl⟩ := h
  simp only [Wallet.start,bind_map_left,mem_support_bind_iff] at ha
  obtain ⟨⟨x,τ⟩,hx,⟨out,ρ⟩,ho,hf⟩ := ha
  let z : Option (Packet F A × W) := x.map (fun v => ((v.1,[]),v.2))
  have before := roImpl_size _ _ n σ ok.prepare size _ hx
  have limit := program_calls (w.prove r) (p.order r) (· matches .inr _) c.wallet ok.roles z
  have after := roImpl_size _ _ _ τ limit before (out,ρ) ho
  change CacheSize answer.2.2 _
  rw [Cost.total,← Nat.add_assoc,← Nat.add_assoc]
  refine finished p w u r c ok (out,ρ) _ after ?_ hf
  intro pkt v e
  have supported := answered (program (w.prove r) (p.order r) z) (x := out) ho
  change out = some (pkt,v) at e
  rw [e] at supported
  cases x with
  | none => simp [z,program_stops] at supported
  | some t =>
    simpa using (program_order (w.prove r) (p.order r) (t.1,[]) t.2 supported).2.2

end Socket.Credential.Ordered.Repeated
