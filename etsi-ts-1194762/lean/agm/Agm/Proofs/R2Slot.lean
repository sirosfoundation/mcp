-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Inv

/-!
# P5.13 The hash-to-curve budget

`handlerH_slot`, `simulateH_slot`, `algRunSt_slot`: with at most `nh` hash-to-curve requests, the
next slot ends at most at `n0 + nh`, so every hash-to-curve answer has a nonzero unit row.
-/

namespace Agm.Bbs
open OracleComp OracleSpec Star GroupModel.Interaction
open scoped ENNReal

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]
variable (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
  (t : Fin (n0 + nh) → G) (A : AlgStarSetting F G m Stmt Proof Commit H Out)

/-- One handler step moves the slot by at most one, and only on a hash-to-curve request. -/
theorem handlerH_slot (q : Explained F (Req H (EReq F Lbl)) (Grp G))
    (st : GState F G H (envH ip x n0 nh genLbl g t).σ) (y)
    (hy : y ∈ support ((handler A (envH ip x n0 nh genLbl g t) q).run st)) :
    y.2.envState.1.slot ≤ st.envState.1.slot + (if isH2cReq q.value.data then 1 else 0) := by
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
            simp [isH2cReq]
      | issue msgs =>
          simp only [hStep] at hz
          split at hz
          · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [isH2cReq]
          · obtain ⟨e, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
            split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;>
              simp [isH2cReq]
      | coins n =>
          simp only [hStep] at hz
          obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [isH2cReq]

/-- **The slot after a prover phase** with at most `b` hash-to-curve requests. -/
theorem simulateH_slot {α : Type}
    (prog : OracleComp (explainedSpec F (Grp G) (Req H (EReq F Lbl)) (Reply F ERep)) α) :
    ∀ (b : ℕ) (st : GState F G H (envH ip x n0 nh genLbl g t).σ),
      IsQueryBoundP prog (fun q => isH2cReq q.value.data = true) b →
      ∀ y ∈ support ((simulateQ (handler A (envH ip x n0 nh genLbl g t)) prog).run st),
        y.2.envState.1.slot ≤ st.envState.1.slot + b := by
  induction prog using OracleComp.inductionOn with
  | pure v =>
      intro b st _ y hy
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp
  | query_bind q next ih =>
      intro b st hq y hy
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hy
      obtain ⟨⟨reply, st1⟩, h1, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
      have hs1 := handlerH_slot ip x n0 nh genLbl g t A q st (reply, st1) h1
      have hs2 := ih reply _ st1 (hq.2 reply) y hy
      by_cases hh : isH2cReq q.value.data = true
      · have hpos : 0 < b := hq.1.resolve_left (not_not.mpr hh)
        simp only [hh, ite_true] at hs1 hs2
        omega
      · simp only [hh, ite_false, Bool.false_eq_true] at hs1 hs2
        omega

/-- **The slot at the end of an honest run** with at most `nh` hash-to-curve requests. -/
theorem algRunSt_slot {Inp : Type} (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp)
    (gens : List G)
    (hq : IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun q => isH2cReq q.value.data = true) nh)
    (z : AlgResult A × (envH ip x n0 nh genLbl g t).σ)
    (hz : z ∈ support (algRunSt A (envH ip x n0 nh genLbl g t) P inp gens)) :
    z.2.1.slot ≤ n0 + nh := by
  simp only [algRunSt] at hz
  obtain ⟨σ₀, h0, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨out, st⟩, h1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨ω, st'⟩, h2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  simp only [support_pure, Set.mem_singleton_iff] at hz h0
  subst hz h0
  have hs := simulateH_slot ip x n0 nh genLbl g t A _ nh _ hq (out, st) h1
  obtain ⟨-, he⟩ := loop_keep A m _ st ω st' h2
  show st'.envState.1.slot ≤ n0 + nh
  rw [he]
  exact hs

end Agm.Bbs
