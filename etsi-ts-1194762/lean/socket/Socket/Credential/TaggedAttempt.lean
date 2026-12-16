-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession
import Socket.Credential.IndependentProduct

/-! # Two independently certified replies on one lazy table

Fix the public preparation and the private openings before sampling the
local tapes. A missing address cancels both reads. Once both addresses
exist the wallet performs both reads, even if packing rejects. A local
return has to reconstruct its own complete cell, including the wide word.
The public simulator installs cells only on a miss of the initial table. -/

namespace Socket.Credential.Tagged
open OracleComp OracleSpec ENNReal

structure Role (T A H R : Type) where
  tape : ProbComp T
  ask : T → Option H
  answer : T → R → A
  cell : A → Option (H × R)

variable {T U A B H R O : Type}

namespace Role

def Readback (c : Role T A H R) : Prop :=
  ∀ t r, c.cell (c.answer t r) = (c.ask t).map (fun h => (h,r))

def Clear (c : Role T A H R) (σ : Cache H R) : Prop :=
  ∀ t h, c.ask t = some h → σ h = none

def Apart (c : Role T A H R) (p : Role U B H R) : Prop :=
  ∀ t u h j, c.ask t = some h → p.ask u = some j → j ≠ h

def fresh [SampleableType R] (c : Role T A H R) : ProbComp A := do
  let t ← c.tape
  let b ← $ᵗ R
  pure (c.answer t b)

end Role

abbrev Result (H R O : Type) := Option O × Cache H R

variable [DecidableEq H] (σ : Cache H R) (join : A → B → Option O)

/-- On a post-read rejection only the output disappears. -/
def assemble (first : A → Option (H × R)) (second : B → Option (H × R))
    (a : A) (b : B) : Result H R O :=
  match first a, second b with
  | some (i,x), some (j,y) =>
    if (σ i).isSome || (σ j).isSome then (none, σ)
    else (join a b,Function.update (Function.update σ i (some x)) j (some y))
  | _, _ => (none, σ)

def simulate (first : A → Option (H × R)) (second : B → Option (H × R))
    (left : ProbComp A) (right : ProbComp B) : ProbComp (Result H R O) := do
  let a ← left
  let b ← right
  pure (assemble σ join first second a b)

variable [SampleableType R] (c : Role T A H R) (p : Role U B H R)

def attempt (t : T) (u : U) : ProbComp (Result H R O) :=
  match c.ask t, p.ask u with
  | some i, some j => do
    let x ← (roStep i).run σ
    let y ← (roStep j).run x.2
    pure (join (c.answer t x.1) (p.answer u y.1),y.2)
  | _, _ => pure (none,σ)

def play : ProbComp (Result H R O) := do
  let t ← c.tape
  let u ← p.tape
  attempt σ join c p t u

theorem on_tapes (rc : c.Readback) (rp : p.Readback) (sep : c.Apart p)
    (hc : c.Clear σ) (hp : p.Clear σ) (t : T) (u : U) :
    attempt σ join c p t u =ᵈ (do
      let x ← $ᵗ R
      let y ← $ᵗ R
      pure (assemble σ join c.cell p.cell (c.answer t x) (p.answer u y))) := by
  cases h : c.ask t <;> cases k : p.ask u
  all_goals simp only [attempt,assemble,rc t,rp u,h,k,Option.map_none,Option.map_some]
  all_goals try exact ((EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _)).symm
  rename_i i j
  have fresh := hc _ _ h
  have other := hp _ _ k
  rw [roStep_run_fresh _ _ fresh,bind_map_left]
  refine EvalDistEq.bind_right _ fun x => ?_
  have miss : Function.update σ i (some x) j = none :=
    (Function.update_of_ne (sep _ _ _ _ h k) _ _).trans other
  rw [roStep_run_fresh _ _ miss,bind_map_left]
  simp only [fresh,other]
  exact EvalDistEq.rfl

theorem factor (rc : c.Readback) (rp : p.Readback) (sep : c.Apart p)
    (hc : c.Clear σ) (hp : p.Clear σ) :
    play σ join c p =ᵈ simulate σ join c.cell p.cell c.fresh p.fresh := by
  unfold play simulate Role.fresh
  simp only [bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine (EvalDistEq.bind_right _ (on_tapes σ join c p rc rp sep hc hp t)).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Only the individual fresh transcript laws are security hypotheses.
The other premises are readback, tag separation and the empty-cell test. -/
theorem local_simulation (rc : c.Readback) (rp : p.Readback) (sep : c.Apart p)
    (hc : c.Clear σ) (hp : p.Clear σ)
    (sc : ProbComp A) (sp : ProbComp B) (core : c.fresh =ᵈ sc) (plugin : p.fresh =ᵈ sp) :
    play σ join c p =ᵈ simulate σ join c.cell p.cell sc sp :=
  (factor σ join c p rc rp sep hc hp).trans
    (core.bind fun _ => plugin.bind_left _)

end Socket.Credential.Tagged
