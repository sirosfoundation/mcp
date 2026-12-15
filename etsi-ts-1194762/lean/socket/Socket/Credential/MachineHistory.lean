-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Machine

/-! # Successful records come from one continuous issuer history

A forwarded refusal may consume tape. A policy rejection is handled
before forwarding and leaves the machine unchanged. Duplicates are kept. -/

open OracleComp OracleSpec
namespace Socket.Credential

variable {F A B T : Type} {L : ℕ} {I : Scheme F L}

namespace Machine

variable {H Chal Msg : Type} (J : Machine I A B T) (k : I.Key)
  (enc : Msg → F) (ok : (Fin L → Msg) → Prop)

inductive History (initial : T) : T → List (Fin L → Msg) → Prop
  | start : History initial initial []
  | next {t log} (prior : History initial t log) (M : Fin L → Msg) (allowed : ok M) :
      History initial (J.call k t (enc ∘ M)).2 (record M (J.call k t (enc ∘ M)).1 log)

theorem History.signed {initial t : T} {log}
    (h : J.History k enc ok initial t log) :
    ∀ M ∈ log, ok M ∧ ∃ before sig, (J.call k before (enc ∘ M)).1 = some sig := by
  induction h with
  | start => simp
  | @next t log prior M allowed ih =>
    intro m hm
    simp only [record] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | old
      · exact ⟨allowed,t,Option.isSome_iff_exists.mp (by assumption)⟩
      · exact ih m old
    · exact ih m hm

variable [DecidableEq H] [SampleableType Chal]

theorem invariant (initial : T) {α : Type} :
    ∀ (P : OracleComp (Phase1Spec H Chal B A Msg L) α) (n : ℕ),
      IsQueryBoundP P (· matches .inl (.inr _)) n →
      ∀ (σ₀ : Cache H Chal) (t : T) (log₀ : List (Fin L → Msg)) (l₀ : List H),
        J.History k enc ok initial t log₀ →
        (∀ h, (σ₀ h).isSome → h ∈ l₀) →
      ∀ z ∈ support ((simulateQ (J.phase k enc ok) P).run (σ₀,t,log₀)),
        (∃ l : List H, l.length ≤ l₀.length + n ∧ ∀ h, (z.2.1 h).isSome → h ∈ l) ∧
          J.History k enc ok initial z.2.2.1 z.2.2.2 := by
  classical
  intro P
  induction P using OracleComp.inductionOn with
  | pure a =>
    intro n _ σ₀ t log₀ l₀ hist hσ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨l₀, by omega, hσ⟩,hist⟩
  | query_bind j f ih =>
    intro n hq σ₀ t log₀ l₀ hist hσ z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us,hs,hz⟩ := hz
    rcases j with (i | h) | M
    · simp only [phase, StateT.run, mem_support_bind_iff] at hs
      obtain ⟨x,hx,hs⟩ := hs
      rw [support_pure,Set.mem_singleton_iff] at hs
      subst hs
      have e : x.2 = σ₀ := roImpl_coin_support i σ₀ x hx
      rw [e] at hz
      exact ih x.1 n (by simpa using hq.2 x.1) σ₀ t log₀ l₀ hist hσ z hz
    · have hn : 0 < n := by simpa using hq.1
      simp only [phase,StateT.run,mem_support_bind_iff] at hs
      obtain ⟨x,hx,hs⟩ := hs
      rw [support_pure,Set.mem_singleton_iff] at hs
      subst hs
      have hx' := roStep_support h σ₀ x hx
      obtain ⟨⟨l,hl,hlσ⟩,hlog⟩ := ih x.1 (n-1) (by simpa using hq.2 x.1) x.2 t log₀ (h :: l₀)
        hist (fun h' hh' => (hx' h' hh').elim (fun e => e ▸ List.mem_cons_self)
          (fun hh => List.mem_cons_of_mem _ (hσ h' hh))) z hz
      exact ⟨⟨l,by simp only [List.length_cons] at hl; omega,hlσ⟩,hlog⟩
    · have next := ih us.1 n (by simpa using hq.2 us.1)
      by_cases good : ok M
      · simp only [phase,StateT.run,ite_eq_left good,support_pure,Set.mem_singleton_iff] at hs
        subst hs
        exact next σ₀ _ _ l₀ (.next hist M good) hσ z hz
      · simp only [phase,StateT.run,ite_eq_right good,support_pure,Set.mem_singleton_iff] at hs
        subst hs
        exact next σ₀ t log₀ l₀ hist hσ z hz

theorem prefixHistory (initial : T) {α : Type} (P : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (n : ℕ) (bound : IsQueryBoundP P (· matches .inl (.inr _)) n)
    (z) (hz : z ∈ support ((simulateQ (J.phase k enc ok) P).run ((fun _ => none),initial,[]))) :
    (∃ l : List H, l.length ≤ n ∧ ∀ h, (z.2.1 h).isSome → h ∈ l) ∧
      J.History k enc ok initial z.2.2.1 z.2.2.2 := by
  simpa only [List.length_nil,zero_add] using
    J.invariant k enc ok initial P n bound _ _ _ [] .start (by simp) _ hz

end Machine
end Socket.Credential
