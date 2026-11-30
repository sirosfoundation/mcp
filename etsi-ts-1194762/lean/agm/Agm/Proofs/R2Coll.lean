-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Slot

/-!
# P5.14 Colliding issued `e`

`handlerH_len`, `handlerH_coll`, `simulateH_coll`, `algRunSt_coll`: with at most `q_s` issuance
requests, two issued `e` coincide with probability at most `q_s·q_s/N` (each fresh `e` is uniform
and hits one of the at most `q_s` earlier ones with probability at most `q_s/N`).
-/

namespace Agm.Bbs
open OracleComp OracleSpec Star GroupModel.Interaction
open scoped ENNReal

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]
variable (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
  (t : Fin (n0 + nh) → G) (A : AlgStarSetting F G m Stmt Proof Commit H Out)

/-- One handler step adds at most one issued record, and only on an issuance request. -/
theorem handlerH_len (q : Explained F (Req H (EReq F Lbl)) (Grp G))
    (st : GState F G H (envH ip x n0 nh genLbl g t).σ) (y)
    (hy : y ∈ support ((handler A (envH ip x n0 nh genLbl g t) q).run st)) :
    y.2.envState.1.issued.length ≤
      st.envState.1.issued.length + (if isIssueReq q.value.data then 1 else 0) := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      rw [handler_hash_run] at hy
      split at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
      · obtain ⟨c, _, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
        simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
  | env r =>
      rw [handler_env_run] at hy
      obtain ⟨p, hp, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rw [envH_run] at hp
      obtain ⟨z, hz, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      cases r with
      | h2c l =>
          simp only [hStep] at hz
          split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;>
            simp [isIssueReq]
      | issue msgs =>
          simp only [hStep] at hz
          split at hz
          · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [isIssueReq]
          · obtain ⟨e, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
            split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;>
              simp [isIssueReq]
      | coins n =>
          simp only [hStep] at hz
          obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [isIssueReq]

/-- **One step's collision**: from distinct issued `e`, a step repeats one with probability at most
(the number issued)`/N` on an issuance request, and `0` otherwise. -/
theorem handlerH_coll [Fintype F] (q : Explained F (Req H (EReq F Lbl)) (Grp G))
    (st : GState F G H (envH ip x n0 nh genLbl g t).σ)
    (hnd : (st.envState.1.issued.map Prod.snd).Nodup) :
    Pr{let y ← (handler A (envH ip x n0 nh genLbl g t) q).run st}[
        ¬ (y.2.envState.1.issued.map Prod.snd).Nodup] ≤
      if isIssueReq q.value.data then (st.envState.1.issued.length : ℝ≥0∞) / Fintype.card F
      else 0 := by
  have zero : (∀ y ∈ support ((handler A (envH ip x n0 nh genLbl g t) q).run st),
      y.2.envState.1.issued = st.envState.1.issued) → ∀ c : ℝ≥0∞,
      Pr{let y ← (handler A (envH ip x n0 nh genLbl g t) q).run st}[
        ¬ (y.2.envState.1.issued.map Prod.snd).Nodup] ≤ c := fun h c =>
    le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hb => hb (by rw [h y hy]; exact hnd))
      zero_le
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      refine zero (fun y hy => ?_) _
      rw [handler_hash_run] at hy
      split at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
      · obtain ⟨c, _, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
        simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
  | env r =>
      cases r with
      | issue msgs =>
          cases hc : st.envState.1.eCache msgs with
          | some e =>
              refine zero (fun y hy => ?_) _
              rw [handler_env_run] at hy
              obtain ⟨p, hp, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
              simp only [support_pure, Set.mem_singleton_iff] at hy
              subst hy
              rw [envH_run] at hp
              obtain ⟨z, hz, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
              simp only [support_pure, Set.mem_singleton_iff] at hp
              subst hp
              simp only [hStep, hc, support_pure, Set.mem_singleton_iff] at hz
              subst hz
              rfl
          | none =>
              simp only [isIssueReq, ite_true]
              rw [handler_env_run, envH_run]
              simp only [hStep, hc, bind_assoc, pure_bind]
              refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _
                (fun e => e ∈ (st.envState.1.issued.map Prod.snd).toFinset) _ (ε := 0)
                fun e _ he => ?_) ?_
              · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hb => ?_)
                apply hb
                split_ifs at hy with hx
                · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
                  subst hy
                  exact hnd
                · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
                  subst hy
                  simp only [List.map_append, List.map_cons, List.map_nil]
                  rw [List.nodup_append]
                  refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
                  simp only [List.mem_singleton] at hb
                  subst hb
                  exact fun hab => he (List.mem_toFinset.mpr (hab ▸ ha))
              · rw [add_zero]
                exact prEvent_mem_le _ _ ((List.toFinset_card_le _).trans (by simp))
      | h2c l =>
          refine zero (fun y hy => ?_) _
          rw [handler_env_run] at hy
          obtain ⟨p, hp, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
          simp only [support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rw [envH_run] at hp
          obtain ⟨z, hz, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
          simp only [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          simp only [hStep] at hz
          split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> rfl
      | coins n =>
          refine zero (fun y hy => ?_) _
          rw [handler_env_run] at hy
          obtain ⟨p, hp, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
          simp only [support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rw [envH_run] at hp
          obtain ⟨z, hz, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
          simp only [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          simp only [hStep] at hz
          obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          rfl

/-- **Collisions in a prover phase** with at most `b` issuance requests: `≤ b·q_s/N`. -/
theorem simulateH_coll [Fintype F] (qs : ℕ) {α : Type}
    (prog : OracleComp (explainedSpec F (Grp G) (Req H (EReq F Lbl)) (Reply F ERep)) α) :
    ∀ (b : ℕ) (st : GState F G H (envH ip x n0 nh genLbl g t).σ),
      IsQueryBoundP prog (fun q => isIssueReq q.value.data = true) b →
      (st.envState.1.issued.map Prod.snd).Nodup → st.envState.1.issued.length + b ≤ qs →
      Pr{let y ← (simulateQ (handler A (envH ip x n0 nh genLbl g t)) prog).run st}[
        ¬ (y.2.envState.1.issued.map Prod.snd).Nodup] ≤ b * ((qs : ℝ≥0∞) / Fintype.card F) := by
  induction prog using OracleComp.inductionOn with
  | pure v =>
      intro b st _ hnd _
      simp [hnd]
  | query_bind q next ih =>
      intro b st hq hnd hlen
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have htail : ∀ p ∈ support ((handler A (envH ip x n0 nh genLbl g t) q).run st),
          ¬ ¬ (p.2.envState.1.issued.map Prod.snd).Nodup →
          Pr{let z ← (simulateQ (handler A (envH ip x n0 nh genLbl g t)) (next p.1)).run p.2}[
            ¬ (z.2.envState.1.issued.map Prod.snd).Nodup] ≤
            ((if isIssueReq q.value.data = true then b - 1 else b : ℕ) : ℝ≥0∞) *
              ((qs : ℝ≥0∞) / Fintype.card F) := by
        intro p hp hpb
        have hl := handlerH_len ip x n0 nh genLbl g t A q st p hp
        refine ih p.1 _ p.2 (hq.2 p.1) (not_not.mp hpb) ?_
        by_cases hh : isIssueReq q.value.data = true
        · have hpos : 0 < b := hq.1.resolve_left (not_not.mpr hh)
          simp only [hh, ite_true] at hl ⊢
          omega
        · simp only [hh, ite_false, Bool.false_eq_true] at hl ⊢
          omega
      refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans
        ((add_le_add (handlerH_coll ip x n0 nh genLbl g t A q st hnd) le_rfl).trans ?_)
      by_cases hh : isIssueReq q.value.data = true
      · have hpos : 0 < b := hq.1.resolve_left (not_not.mpr hh)
        simp only [hh, ite_true]
        have h1 : (st.envState.1.issued.length : ℝ≥0∞) / Fintype.card F ≤
            1 * ((qs : ℝ≥0∞) / Fintype.card F) := by
          rw [one_mul]
          exact ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _
        refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
        rw [← add_mul, ← Nat.cast_one, ← Nat.cast_add]
        congr 2
        omega
      · simp [hh]

/-- **Collisions of issued `e` in an honest run** with at most `q_s` issuance requests. -/
theorem algRunSt_coll [Fintype F] (qs : ℕ) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G)
    (hq : IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun q => isIssueReq q.value.data = true) qs) :
    Pr{let z ← algRunSt A (envH ip x n0 nh genLbl g t) P inp gens}[
        ¬ (z.2.1.issued.map Prod.snd).Nodup] ≤ qs * ((qs : ℝ≥0∞) / Fintype.card F) := by
  simp only [algRunSt, pure_bind]
  refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _
    (fun p => ¬ (p.2.envState.1.issued.map Prod.snd).Nodup) _ (ε := 0) fun p hp hpb => ?_) ?_
  · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => hpb ?_)
    obtain ⟨⟨ω, st'⟩, h2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨-, he⟩ := loop_keep A m _ p.2 ω st' h2
    rw [← he]
    exact hb
  · rw [add_zero]
    exact simulateH_coll ip x n0 nh genLbl g t A qs _ qs _ hq (by simp) (by simp)

end Agm.Bbs
