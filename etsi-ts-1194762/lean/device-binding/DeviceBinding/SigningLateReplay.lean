-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLateGame

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)

omit [Fintype F] in
private theorem pointSeen_append_iff (G Q : P) (hash : Msg → F) (target : LateTarget P Msg)
    (log added : Log F Msg) (hclean : ¬ PointSeen G Q hash target log) :
    PointSeen G Q hash target (log ++ added) ↔
      ∃ entry ∈ added, PointMatches G Q hash target entry := by
  constructor
  · rintro ⟨entry, hm, hp⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (hclean ⟨entry, hm, hp⟩).elim
    · exact ⟨entry, hm, hp⟩
  · rintro ⟨entry, hm, hp⟩
    exact ⟨entry, List.mem_append_right log hm, hp⟩

open Classical in
/-- Each new signing response has a bounded chance of reaching the fixed message and
point. Signing other messages or sampling private coins cannot create this event. -/
theorem signingStep_point_loss (hG : G ≠ 0) (target : LateTarget P Msg)
    (log : Log F Msg) (hclean : ¬ PointSeen G (d • G) hash target log)
    (q : (SigningSpec F Msg).Domain) :
    Pr{let z ← ((signingImpl xModOrder G hash d q).run log)}[PointSeen G (d • G) hash target z.2] ≤
      if q.isRight then 2 / (Fintype.card ↥(usableNonces xModOrder G d (hash target.message)) : ℝ≥0∞)
      else 0 := by
  cases q with
  | inl n =>
      rw [signingCoins_run]
      simp [prEvent_norm, hclean]
  | inr request =>
      rw [signingRequest_run]
      simp only [Sum.isRight_inr, ite_true, prEvent_norm]
      by_cases hm : request = target.message
      · subst request
        refine (prEvent_congr _ _
          (fun reply => ∃ signature, reply = some signature ∧
            (verificationPoint G (d • G) (hash target.message) signature = target.presentedK ∨
              verificationPoint G (d • G) (hash target.message) signature = -target.presentedK))
          ?_).le.trans (randomizedSign_point_collision_le xModOrder G target.presentedK hG d _)
        intro reply
        cases reply with
        | none => simp [hclean]
        | some signature =>
            rw [pointSeen_append_iff G (d • G) hash target _ _ hclean]
            simp [PointMatches]
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun reply _ => ?_) zero_le
        cases reply with
        | none => exact hclean
        | some signature =>
            rw [pointSeen_append_iff G (d • G) hash target _ _ hclean]
            simp [PointMatches, hm]

/-- At most n adaptive calls forwarded to the external signer cost n times the
per-request collision bound for the previously fixed message and point. -/
theorem replayPointLoss {A : Type} (pc : OracleComp (SigningSpec F Msg) A)
    (hG : G ≠ 0) (target : LateTarget P Msg) :
    ∀ (n : ℕ) (log : Log F Msg), IsQueryBoundP pc (fun q => q.isRight = true) n →
      (¬ PointSeen G (d • G) hash target log) →
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d) pc).run log)}[
        PointSeen G (d • G) hash target z.2] ≤
        n * (2 / (Fintype.card ↥(usableNonces xModOrder G d (hash target.message)) : ℝ≥0∞)) := by
  let b : ℝ≥0∞ := 2 / (Fintype.card ↥(usableNonces xModOrder G d (hash target.message)) : ℝ≥0∞)
  induction pc using OracleComp.inductionOn with
  | pure out =>
      intro n log _ hclean
      simp [hclean]
  | query_bind q next ih =>
      intro n log hq hclean
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hStep := signingStep_point_loss xModOrder G hash d hG target log hclean q
      refine (prEvent_bind_le_prEvent_add_of_support _ _
        (fun z => PointSeen G (d • G) hash target z.2) _
        (ε := ((if q.isRight = true then n - 1 else n : ℕ) : ℝ≥0∞) * b)
        fun p _ hgood => ih p.1 _ p.2 (hq.2 p.1) hgood).trans ?_
      refine (add_le_add hStep le_rfl).trans ?_
      by_cases hr : q.isRight = true
      · have hn : 0 < n := hq.1.resolve_left (not_not.mpr hr)
        simp only [hr, ite_true]
        change b + ((n - 1 : ℕ) : ℝ≥0∞) * b ≤ n * b
        apply le_of_eq
        calc b + ((n - 1 : ℕ) : ℝ≥0∞) * b = (1 + ((n - 1 : ℕ) : ℝ≥0∞)) * b := by
              rw [add_mul, one_mul]
          _ = n * b := by
              rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (n - 1) = n by omega]
      · simp [hr, b]

/-- Original message freshness and a late exact recovery imply full signature freshness,
up to the collision cost of all new signing calls forwarded by the replays. -/
theorem lateOriginalWin_le_full (hG : G ≠ 0) (client : LateReplayClient F P Msg) (n M : ℕ)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (d • G) st) (fun q => q.isRight = true) n)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G d (hash message))) :
    Pr{let r ← (lateReplayRun xModOrder G hash d client)}[
      LateOriginalWin xModOrder G (d • G) hash r] ≤
      Pr{let r ← (lateReplayRun xModOrder G hash d client)}[
        LateFullWin xModOrder G (d • G) hash r] + n * (2 / (M : ℝ≥0∞)) := by
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _ _).trans (add_le_add le_rfl ?_)
  unfold lateReplayRun
  refine prEvent_bind_le_of_forall_le _ _ _ fun original => ?_
  rcases original with ⟨⟨target, st⟩, log⟩
  simp only [prEvent_norm]
  cases target with
  | none =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => by
        obtain ⟨_, _, ht, _⟩ := h.1
        cases ht) zero_le
  | some target =>
      by_cases hfresh : MessageFresh log target.message
      · have hclean := not_pointSeen_of_messageFresh G (d • G) hash target log hfresh
        have hReplay := replayPointLoss xModOrder G hash d (client.replays (d • G) st)
          hG target n log (hBudget st) hclean
        refine (prEvent_mono_of_support _ _
          (fun z => PointSeen G (d • G) hash target z.2) fun z _ gap => ?_).trans (hReplay.trans ?_)
        · obtain ⟨other, ht, _, hSeen⟩ :=
            lateGap_pointSeen xModOrder G (d • G) hash _ gap.1 gap.2
          cases ht
          exact hSeen
        · gcongr
          exact_mod_cast hNonces target.message
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => by
          obtain ⟨other, _, ht, _, hf, _⟩ := h.1
          cases ht
          exact hfresh hf) zero_le

/-- At a fixed enrolled key, success with a late signature at the original message and
point is bounded by the named full-log strong forgery reduction and n times two over M.
The budget n counts fresh calls to the external signing challenger across all replays. -/
theorem lateOriginalWin_le_reduction (hG : G ≠ 0) (client : LateReplayClient F P Msg)
    (fallback : Msg) (n M : ℕ)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (d • G) st) (fun q => q.isRight = true) n)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G d (hash message))) :
    Pr{let r ← (lateReplayRun xModOrder G hash d client)}[
      LateOriginalWin xModOrder G (d • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d)
        (lateForgeryReduction client fallback (d • G))).run [])}[
        StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2] + n * (2 / (M : ℝ≥0∞)) := by
  exact (lateOriginalWin_le_full xModOrder G hash d hG client n M hBudget hNonces).trans
    (add_le_add (lateFullWin_le_reduction xModOrder G hash d client fallback) le_rfl)

end DeviceBinding.Signing
