-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyPrivacy

/-! # The existing two-role schedule as the width-two instance

Program equalities include every cache, early and late stops, and
arbitrary local tapes and model outputs.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal
open Tagged (Result Role)

variable {T U A B H R O : Type}

abbrev Duo (X Y : Type) : Fin 2 → Type := Fin.cases X (fun _ => Y)

def both (x : T) (y : U) : ∀ i, Duo T U i :=
  Fin.cons (α := Duo T U) x (fun _ => y)

def two (c : Role T A H R) (p : Role U B H R) :
    ∀ i, Role (Duo T U i) (Duo A B i) H R := Fin.cases c (fun _ => p)

theorem gather_two (f : Fin 2 → Option H) :
    gather f = (do
      let x ← f 0
      let y ← f 1
      pure ![x,y]) := by
  cases a : f 0 with
  | none => exact gather_missing f 0 a
  | some x =>
    cases b : f 1 with
    | none => exact gather_missing f 1 b
    | some y =>
      refine (gather_all f ![x,y]).mpr ?_
      intro i
      fin_cases i
      · exact a
      · exact b

theorem draw_two (draw : ∀ i, ProbComp (Duo T U i)) (k : (∀ i, Duo T U i) → ProbComp O) :
    (Independent.packages draw >>= k) = (do
      let t ← draw 0
      let u ← draw 1
      k (both t u)) := by
  simp only [Independent.packages,bind_assoc,bind_map_left,map_pure,pure_bind]
  refine bind_congr fun t => bind_congr fun u => congrArg k ?_
  funext i
  fin_cases i <;> rfl

variable [DecidableEq H] (σ : Cache H R) (join : A → B → Option O)
    (c : Role T A H R) (p : Role U B H R)
    (left : A → Option (H × R)) (right : B → Option (H × R))

def binaryPack (v : ∀ i, Duo A B i) := join (v 0) (v 1)

def cells : ∀ i, Duo A B i → Option (H × R) := Fin.cases left (fun _ => right)

theorem assemble_two (a : A) (b : B) :
    assemble σ (binaryPack join) (cells left right) (both a b) =
      Tagged.assemble σ join left right a b := by
  have K : gather (fun i => cells left right i (both a b i)) = (do
      let x ← left a
      let y ← right b
      pure ![x,y]) := gather_two _
  have E : binaryPack join (both a b) = join a b := rfl
  rw [assemble,K,E]
  cases hx : left a with
  | none => simp [Tagged.assemble,hx]
  | some x =>
    cases hy : right b with
    | none => simp [Tagged.assemble,hx,hy]
    | some y =>
      cases i : σ x.1 <;> cases j : σ y.1 <;>
        simp [Tagged.assemble,hx,hy,Fin.forall_fin_two,i,j,write]

theorem simulate_two (sc : ProbComp A) (sp : ProbComp B) :
    simulate σ (binaryPack join) (cells left right)
      (Fin.cases sc (fun _ => sp)) = Tagged.simulate σ join left right sc sp := by
  rw [simulate,map_eq_bind_pure_comp,draw_two,Tagged.simulate]
  refine bind_congr fun a => bind_congr fun b => ?_
  exact congrArg pure (assemble_two σ join left right a b)

variable [SampleableType R]

theorem attempt_two (t : T) (u : U) :
    attempt σ (binaryPack join) (two c p) (both t u) = Tagged.attempt σ join c p t u := by
  have K : keys (two c p) (both t u) = (do
      let x ← c.ask t
      let y ← p.ask u
      pure ![x,y]) := gather_two _
  cases h : c.ask t <;> cases k : p.ask u
  all_goals simp only [attempt,K,Tagged.attempt,h,k]
  all_goals try rfl
  change (reads σ ![_,_] >>= _) = _
  rw [reads_succ]
  simp only [reads_succ,bind_assoc,pure_bind]
  rfl

theorem play_two :
    play σ (binaryPack join) (two c p) = Tagged.play σ join c p := by
  rw [play,draw_two,Tagged.play]
  exact bind_congr fun t => bind_congr fun u => attempt_two σ join c p t u

end Socket.Credential.TaggedFamily
