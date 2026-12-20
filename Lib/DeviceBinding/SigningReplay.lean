-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningCollision
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)

theorem signingCoins_run (n : ℕ) (log : Log F Msg) :
    ((signingImpl xModOrder G hash d (.inl n)).run log) =
      (fun coin => (coin, log)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :=
  rfl

theorem signingRequest_run (message : Msg) (log : Log F Msg) :
    (signingImpl xModOrder G hash d (.inr message)).run log =
      (fun reply => (reply, match reply with
        | none => log
        | some signature => log ++ [(message, signature)])) <$>
        randomizedSign xModOrder G d (hash message) := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- A handler step preserves the input log as a prefix and only appends its successful
signing response. -/
theorem signingStep_log_extension (q : (SigningSpec F Msg).Domain) (log : Log F Msg)
    (z : (SigningSpec F Msg).Range q × Log F Msg)
    (hz : z ∈ support ((signingImpl xModOrder G hash d q).run log)) :
    ∃ added, z.2 = log ++ added := by
  cases q with
  | inl n =>
      rw [signingCoins_run, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨[], (List.append_nil _).symm⟩
  | inr message =>
      rw [signingRequest_run, support_map] at hz
      obtain ⟨reply, _, rfl⟩ := hz
      cases reply with
      | none => exact ⟨[], (List.append_nil _).symm⟩
      | some signature => exact ⟨[(message, signature)], rfl⟩

/-- Every execution of a signing-oracle computation extends the input log. -/
theorem signingRun_log_extension {A : Type} (pc : OracleComp (SigningSpec F Msg) A)
    (log : Log F Msg) (z : A × Log F Msg)
    (hz : z ∈ support ((simulateQ (signingImpl xModOrder G hash d) pc).run log)) :
    ∃ added, z.2 = log ++ added := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query (signingImpl xModOrder G hash d)
    (fun s => ∃ added, s = log ++ added) ?_ pc log ⟨[], (List.append_nil _).symm⟩ z hz
  intro q s hs out hout
  obtain ⟨previous, hprevious⟩ := hs
  obtain ⟨added, hadded⟩ := signingStep_log_extension xModOrder G hash d q s out hout
  exact ⟨previous ++ added, by rw [hadded, hprevious, List.append_assoc]⟩

/-- The issued signatures from every forwarded replay extend the original log snapshot. -/
theorem loggedReplayRun_log_extension (client : ReplayClient F P Msg) (r : LoggedOutcome F P Msg)
    (hr : r ∈ support (loggedReplayRun xModOrder G hash d client)) :
    ∃ added, r.allLog = r.originalLog ++ added := by
  simp only [loggedReplayRun] at hr
  obtain ⟨⟨⟨claim, privateState⟩, originalLog⟩, _, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  obtain ⟨⟨out, allLog⟩, hReplay, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact signingRun_log_extension xModOrder G hash d _ originalLog (out, allLog) hReplay

omit [Fintype F] in
/-- Global freshness implies original freshness when all replay signatures are kept. -/
theorem allReplayWin_implies_original (r : LoggedOutcome F P Msg)
    (hlog : ∃ added, r.allLog = r.originalLog ++ added)
    (hwin : AllReplayWin xModOrder G (d • G) hash r) :
    OriginalWin xModOrder G (d • G) hash r := by
  obtain ⟨added, hadded⟩ := hlog
  obtain ⟨claim, hc, hpoint, hvalid, hfresh⟩ := hwin
  refine ⟨claim, hc, hpoint, hvalid, ?_⟩
  rintro ⟨entry, hm, he⟩
  apply hfresh
  exact ⟨entry, hadded ▸ List.mem_append_left added hm, he⟩

open Classical in
/-- One step can remove freshness only on a signing query, and only by repeating the target
on the exact same message. -/
theorem signingStep_freshness_loss (message : Msg) (target : Signature F) (hs : target.2 ≠ 0)
    (log : Log F Msg) (hfresh : Fresh log message target) (q : (SigningSpec F Msg).Domain) :
    Pr{let z ← ((signingImpl xModOrder G hash d q).run log)}[¬ Fresh z.2 message target] ≤
      if q.isRight then 2 / (Fintype.card ↥(usableNonces xModOrder G d (hash message)) : ℝ≥0∞)
      else 0 := by
  cases q with
  | inl n =>
      rw [signingCoins_run]
      simp [prEvent_norm, hfresh]
  | inr request =>
      rw [signingRequest_run]
      simp only [Sum.isRight_inr, ite_true, prEvent_norm]
      by_cases hm : request = message
      · subst request
        refine (prEvent_congr _ _
          (fun reply => ∃ signature, reply = some signature ∧ UpToSign signature target) ?_).le.trans
          (randomizedSign_collision_le xModOrder G d (hash message) target hs)
        intro reply
        cases reply with
        | none => simp [hfresh]
        | some signature =>
            rw [not_fresh_append_iff _ _ _ _ hfresh]
            simp
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun reply _ => ?_) zero_le
        cases reply with
        | none => exact fun h => h hfresh
        | some signature =>
            rw [not_fresh_append_iff _ _ _ _ hfresh]
            simp [hm]

/-- At most n adaptive replay signing queries repeat a target that was fresh in the
original run with probability n times the single-query bound. -/
theorem replayFreshnessLoss {A : Type} (pc : OracleComp (SigningSpec F Msg) A)
    (message : Msg) (target : Signature F) (hs : target.2 ≠ 0) :
    ∀ (n : ℕ) (log : Log F Msg), IsQueryBoundP pc (fun q => q.isRight = true) n →
      Fresh log message target →
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d) pc).run log)}[
        ¬ Fresh z.2 message target] ≤
        n * (2 / (Fintype.card ↥(usableNonces xModOrder G d (hash message)) : ℝ≥0∞)) := by
  let b : ℝ≥0∞ := 2 / (Fintype.card ↥(usableNonces xModOrder G d (hash message)) : ℝ≥0∞)
  induction pc using OracleComp.inductionOn with
  | pure out =>
      intro n log _ hfresh
      simp [hfresh]
  | query_bind q next ih =>
      intro n log hq hfresh
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hStep := signingStep_freshness_loss xModOrder G hash d message target hs log hfresh q
      refine (prEvent_bind_le_prEvent_add_of_support _ _
        (fun z => ¬ Fresh z.2 message target) _
        (ε := ((if q.isRight = true then n - 1 else n : ℕ) : ℝ≥0∞) * b)
        fun p _ hgood => ih p.1 _ p.2 (hq.2 p.1) (not_not.mp hgood)).trans ?_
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

end DeviceBinding.Signing
