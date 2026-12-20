-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueTrace

/-! # Attribution with a public credential reader and private predicate readers

The statements refer to a single original run. Even if each predicate
extractor uses the private coins of a simulated issuer, a signature
forgery can be reported by the committed-disclosure client alone.
The binding program simulates the issuer itself. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description)

variable (i : Issuer d) (p : Wallet d i) (e : CoreReader d i p) (t : Tape d i p)
local notation "m" => d.point.whole
local notation "wp" => (wallet d i p t)
local notation "SideView" => (Base d i p t)
variable (r : Remaining d i p t)
local notation "rr" => (readers d i p e t r)
local notation "run" => (actual d.point.whole d.c wp rr)

theorem trial_law : Prod.fst <$> trial d i p e =ᵈ play d i p := by
  rw [trial,map_bind]
  refine EvalDistEq.trans ?_ (show play d i p >>= pure =ᵈ play d i p by simp)
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const (invoke d i p e z) (pure z)

theorem run_law :
    (fun z => (visible d i p t z).1) <$> run =ᵈ play d i p := by
  have H := (retained d i p e t r).map Prod.fst
  rw [Functor.map_map] at H
  exact H.trans (trial_law d i p e)

/-- The credential reader outputs the actual vector, authentication
and blindings. Predicate witnesses exist for these same values.
The log contains the vector, not necessarily this signature. -/
def supported (y : Sample d i p) : Prop :=
  let v := sent d i p y.1
  ∃ w, y.2 = some w ∧ w.1 ∈ y.1.2.1.2.2 ∧
    i.allows (key d i p y.1) w.1 = true ∧
    (∃ tape a, (i.sign y.1.2.1.1 tape w.1).1 = some a) ∧
    (∃ aux, claim d.verify d.phi v.1 (key d i p y.1) w.1 w.2.1 aux) ∧
    v.2.1 = d.c.vector y.1.1.1 (w.1 ∘ v.1.committed) w.2.2

def missing (y : Sample d i p) : Prop :=
  accepts d i p y.1 ∧ ¬ supported d i p y

theorem delivers (z : Joint d i p t)
    (w : (active m wp z.1).Witness) (ρ : Fin d.N → d.R)
    (ex : Abstract.recover (active m wp z.1) z.2 = some (w,ρ)) :
    (visible d i p t z).2 = some (w.messages,w.credential,ρ) := by
  rw [Abstract.recover,extractAll] at ex
  split at ex
  next h =>
    have head := (Option.some_get (h 0)).symm
    let take := fun x : Evidence (active m wp z.1) d.R 0 =>
      (x.2.1,x.2.2,fun j => (x.1 j).2)
    have eq := congrArg (fun y : (active m wp z.1).Witness × (Fin d.N → d.R) =>
      (y.1.messages,y.1.credential,y.2)) (Option.some.inj ex)
    exact (congrArg (Option.map take) head).trans (congrArg some eq)
  next => contradiction

theorem split (z : Joint d i p t)
    (reach : (visible d i p t z).1 ∈ support (play d i p))
    (bad : missing d i p (visible d i p t z)) :
    (Selected.accepts m wp z.1 ∧ ¬ succeeds m d.c wp z) ∨
      forgery d i (deliver d i p (visible d i p t z)) := by
  by_cases ok : succeeds m d.c wp z
  · obtain ⟨w,ρ,actualW,valid,opens,_⟩ := ok
    have result := delivers d i p t z w ρ actualW
    right
    refine ⟨w.messages,w.credential,congrArg (Option.map (signed d)) result,valid.1,
      fun mem => ?_⟩
    have logEntry := live d i p _ reach w.messages mem
    exact bad.2 ⟨_,result,mem,logEntry.1,logEntry.2,⟨w.aux,valid⟩,opens⟩
  · exact .inl ⟨checks d i p t z.1 bad.1,ok⟩

noncomputable def pluginLoss (j : Fin d.P) :=
  Pr{let z ← localRun m d.c wp j.succ (r j)}[missed m d.c wp j.succ z]

noncomputable def bindLoss := charge m d.c wp rr

noncomputable def win := Pr{let z ← play d i p}[unsupported d i p z]

noncomputable def recoveryLoss := Pr{let z ← trial d i p e}[missing d i p z]

theorem win_le : win d i p ≤ recoveryLoss d i p e := by
  erw [win,← (trial_law d i p e).prEvent_eq,prEvent_map,recoveryLoss]
  refine prEvent_mono _ _ _ (fun z hz => ⟨hz.1,?_⟩)
  rintro ⟨w,_,mem,ok,_,⟨aux,good⟩,opens⟩
  exact hz.2 ⟨w.1,mem,ok,w.2.1,aux,good,w.2.2,opens⟩

theorem recovery :
    recoveryLoss d i p e ≤
      (cdLoss d i p e + ∑ j, pluginLoss d i p t r j) + bindLoss d i p e t r +
        advantage d i p e := by
  let rates := Fin.cons (α := fun _ => ℝ≥0∞)
    (cdLoss d i p e) (pluginLoss d i p t r)
  have miss : ∀ j, Pr{let z ← localRun m d.c wp j (rr j)}[missed m d.c wp j z] ≤ rates j := by
    intro j
    cases j using Fin.cases with
    | zero => exact cd_le d i p e t
    | succ j => exact le_rfl
  have fail := aggregate m d.c wp rr rates miss
  erw [Fin.sum_univ_succ rates] at fail

  erw [recoveryLoss,← (retained d i p e t r).prEvent_eq,prEvent_map,advantage_eq,
    ← (retained d i p e t r).prEvent_eq,prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => split d i p t z ?_ bad)).trans
    ((prEvent_or_le _ _ _).trans (add_le_add fail le_rfl))
  rw [← support_eq_of_evalDistEq (run_law d i p e t r),support_map]
  exact ⟨_,hz,rfl⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
