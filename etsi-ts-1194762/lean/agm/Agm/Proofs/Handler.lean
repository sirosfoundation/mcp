-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.GameInv

/-!
# P2.2 One step of the handler: invariant and bad challenge

- `handler_step`: a step keeps `Inv` (given the certificate of the query) and appends the reply's
  group elements to the basis;
- `handler_bad`: from a state that is not bad, one step makes it bad with probability at most
  `ℓ/N` for a hash request, and `0` otherwise.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G]

omit [DecidableEq F] in
/-- One handler step keeps `Inv` and appends the reply's group elements. -/
theorem handler_step (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env unifSpec G E ER) (st : GState F G H env.σ) (hst : Inv A st)
    (q : Explained F (Req H E) (Grp G)) (hq : q.Valid fun _ => st.basis)
    (reply : Message (Reply F ER q.value.data) (Grp G)) (t : GState F G H env.σ)
    (h : (reply, t) ∈ support ((handler A env q).run st)) :
    Inv A t ∧ t.basis = st.basis ++ reply.groups () := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      simp only [handler, StateT.run] at h
      cases hc : st.cache (hh, groups ()) with
      | some e =>
          simp only [hc, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hst, by simp⟩
      | none =>
          simp only [hc] at h
          rw [mem_support_bind_iff] at h
          obtain ⟨c, _, h⟩ := h
          simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨⟨fun key e En he hE => ?_, fun key e he hk => ?_, fun key e En he hE => ?_⟩,
            by simp⟩
          · by_cases hk : key = (hh, groups ())
            · subst hk
              simp only [Function.update_self, Option.some.injEq] at he
              subst he
              split_ifs at hE with hg
              · simp only [Option.some.injEq] at hE
                subst hE
                exact le_refl _
            · simp only [Function.update_of_ne hk] at he
              exact hst.len key e En he hE
          · by_cases hk' : key = (hh, groups ())
            · subst hk'
              simp only [Function.update_self, Option.some.injEq] at he
              subst he
              simp only at hk
              simp [hk]
            · simp only [Function.update_of_ne hk'] at he
              exact hst.wf key e he hk
          · by_cases hk : key = (hh, groups ())
            · subst hk
              simp only [Function.update_self, Option.some.injEq] at he
              subst he
              split_ifs at hE with hg
              · simp only [Option.some.injEq] at hE
                subst hE
                refine ⟨hg, ?_⟩
                simp only [List.take_length]
                exact hq ()
            · simp only [Function.update_of_ne hk] at he
              exact hst.expl key e En he hE
  | env r =>
      simp only [handler, StateT.run] at h
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨⟨rep, gs⟩, σ'⟩, _, h⟩ := h
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨inv_append A st hst gs σ', rfl⟩

omit [Field F] in
/-- A uniform challenge lands in a set of at most `ℓ` values with probability at most `ℓ/N`. -/
theorem prEvent_mem_le [Fintype F] (S : Finset F) (ℓ : ℕ) (hS : S.card ≤ ℓ) :
    Pr{let c ← $ᵗ F}[c ∈ S] ≤ (ℓ : ℝ≥0∞) / Fintype.card F := by
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2).trans hS

/-- From a state that is not bad, one step is bad with probability at most `ℓ/N` (hash) or `0`. -/
theorem handler_bad [Fintype F] (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (hB : A.BadBound) (env : Env unifSpec G E ER) (st : GState F G H env.σ) (hst : Inv A st)
    (hnb : ¬ StBad A st) (q : Explained F (Req H E) (Grp G)) :
    Pr{let p ← (handler A env q).run st}[StBad A p.2] ≤
      if q.value.data.isHash then (A.ell : ℝ≥0∞) / Fintype.card F else 0 := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      simp only [Req.isHash, ite_true]
      simp only [handler, StateT.run]
      cases hc : st.cache (hh, groups ()) with
      | some e => simp [hnb]
      | none =>
          simp only [liftM, monadLift_self, bind_pure_comp, prEvent_map]
          refine le_trans (prEvent_mono _ _ _ fun c hbad => ?_)
            (prEvent_mem_le (A.badOf st.basis hh (coeffs ())) A.ell (hB _ _ _))
          obtain ⟨key, e, En, he, hE, hb⟩ := hbad
          by_cases hk : key = (hh, groups ())
          · subst hk
            simp only [Function.update_self, Option.some.injEq] at he
            subst he
            split_ifs at hE with hg
            simp only [Option.some.injEq] at hE
            subst hE
            simpa [List.take_length] using hb
          · simp only [Function.update_of_ne hk] at he
            exact (hnb ⟨key, e, En, he, hE, hb⟩).elim
  | env r =>
      simp only [Req.isHash]
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun p hp hbad => ?_)
      simp only [handler, StateT.run] at hp
      rw [mem_support_bind_iff] at hp
      obtain ⟨⟨⟨rep, gs⟩, σ'⟩, _, hp⟩ := hp
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hnb ((stBad_append_iff A st hst gs σ').mp hbad)

end Agm
