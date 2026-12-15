-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveDisclosure
import Socket.Credential.MenuReliability
import Socket.Credential.PublicHiding

/-! # Exact and bounded reuse guarantees for committed disclosure

A finite slot budget suffices for bounded honest failure. For perfect
local completeness, every reached request succeeds. With perfect local
simulation the full history has a public simulator for an arbitrary
request family. Each execution makes only finitely many presentations. -/

namespace Socket.Credential.Disclosure.Abstract.Reuse.Menu

open Independent Session Session.Visible OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I H : Type} {L N P : ℕ}
    {S Y : Fin (P+1) → Type}
    (M : Menu F R U G PK A Context I L N P S Y) (c : Commitment F R U G)
    (play : Rounds H I U G N S Y) (start : Setup U S → H)

def rejects (a : Setup U S) (i : I) (y : Response N G Y) :=
  ¬ accepted (M.request i) (M.real i) a.1 (M.issuer i) (restore a y).2

theorem adaptiveFailure (slots : List I) (w : M.Inputs)
    (valid : ∀ i ∈ slots, M.Eligible w i)
    (allowed : ∀ a ∈ support (install c M.params),
      Allowed (M.answerReal c w) a (play a) (start a) slots)
    (ε : I → Fin (P+1) → ℝ≥0∞)
    (each : ∀ i ∈ slots, ∀ u ∈ support c.setup,
      LocalCompleteness (M.request i) c (M.real i) u (M.issuer i) (ε i)) :
    Pr{let z ← M.history c play start w}[Rejected M.rejects z.1 z.2] ≤
      cost slots (fun i => ∑ j, ε i j) := by
  refine reliability _ _ _ play start _ allowed _ (fun i hi => ?_)
  have E := passes (M.request i) c (M.real i) (M.issuer i) (ε i) (each i hi) (w i) (valid i hi)
  rw [M.installed] at E
  exact E

theorem adaptivePerfect (w : M.Inputs) (valid : ∀ i, M.Eligible w i)
    (each : ∀ i, ∀ u ∈ support c.setup, Perfect (M.request i) c (M.real i) u (M.issuer i)) :
    Pr{let z ← M.history c play start w}[¬Rejected M.rejects z.1 z.2] = 1 := by
  refine perfect_history _ _ _ play start (fun i => ?_)
  unfold answerReal rejects
  rw [← M.installed i,actual_eq,prEvent_map]
  simp only [not_not,restore_split]
  exact
    perfect (M.request i) c (M.real i) (M.issuer i) (each i) (w i) (valid i)

/-- The setup distributions may be specified separately. Each nonempty
family with a true statement and perfect local simulation already
forces equality of the visible setup laws. -/
theorem equalParameters [Nonempty I] (w : M.Inputs) (valid : ∀ i, M.Eligible w i)
    (laws : ∀ i, ∀ u ∈ support c.setup,
      LocalPrivacy (M.request i) c (M.real i) (M.sim i) u (M.issuer i) (fun _ => 0))
    (hide : ∀ u ∈ support c.setup, ∀ m : F, c.apply u m <$> c.coins u =ᵈ c.dummy u) :
    install c M.params =ᵈ install c M.simParams := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have E := privacy_of_hiding (M.request i) c (M.real i) (M.sim i) (M.issuer i)
    (fun _ => 0) (laws i) hide (w i) (valid i)
  rw [Finset.sum_const_zero] at E
  have D := (distance_map split _ _).trans E
  rw [← actual_eq,← ideal_eq,M.installed,M.simulated] at D
  exact eq_of_zero ((setup_le _ _ _ _).trans D)

theorem adaptiveExact [Nonempty I] (w : M.Inputs) (valid : ∀ i, M.Eligible w i)
    (laws : ∀ i, ∀ u ∈ support c.setup,
      LocalPrivacy (M.request i) c (M.real i) (M.sim i) u (M.issuer i) (fun _ => 0))
    (hide : ∀ u ∈ support c.setup, ∀ m : F, c.apply u m <$> c.coins u =ᵈ c.dummy u) :
    M.history c play start w =ᵈ M.simulatedHistory c play start := by
  have setup := M.equalParameters c w valid laws hide
  have localLaw (a : Setup U S) (ha : a ∈ support (install c M.params)) (i : I) :
      M.answerReal c w a i =ᵈ M.answerSim c a i := by
    have E := privacy_of_hiding (M.request i) c (M.real i) (M.sim i) (M.issuer i)
      (fun _ => 0) (laws i) hide (w i) (valid i)
    rw [Finset.sum_const_zero] at E
    have D := (distance_map split _ _).trans E
    rw [← actual_eq,← ideal_eq,M.installed,M.simulated] at D
    have same := (eq_of_zero D).trans (setup.symm.bind_left
      (fun x => Prod.mk x <$> M.answerSim c x i))
    exact Commitment.supported_law _ (fun x => M.answerReal c w x i)
      (fun x => M.answerSim c x i) same a ha
  unfold history simulatedHistory interact showWith
  refine EvalDistEq.trans ?_ (setup.bind_left _)
  apply EvalDistEq.bind_congr_of_support
  intro a ha
  refine EvalDistEq.map ?_ _
  suffices H : ∀ (ts : List (Visible.Round H I (Response N G Y))) h,
      run (answer (M.answerReal c w) a) ts h () =ᵈ run (answer (M.answerSim c) a) ts h ()
      from H _ _
  intro ts
  induction ts with
  | nil => intro h; exact EvalDistEq.rfl
  | cons t ts ih =>
    intro h
    rw [run,run]
    refine EvalDistEq.bind_right _ (fun q => ?_)
    refine EvalDistEq.trans ((localLaw a ha q.1).map (fun b => (b,())) |>.bind_left _) ?_
    refine EvalDistEq.bind_right _ (fun out => ?_)
    exact (ih _).bind_left _

end Socket.Credential.Disclosure.Abstract.Reuse.Menu
