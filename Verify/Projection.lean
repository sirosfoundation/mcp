-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Public

/-! Relate the two-service syntax to the delayed ideal history. The
verification service sees the current table. It cannot change a signing row. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k n : ℕ} {S A B Raw : Type}
    (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (pol : Policy L Raw)
    [DecidableEq (Address L N D)] (exit : S → A)
    (finish : A → Exposure.Tbl L N D → ProbComp B)
local notation "Ch" => channel p pm pol
local notation "Controller" => Local L n Raw S
local notation "Run" => Code L N D k Raw A
local notation "Server" => publicStep p x pol
local notation "V" => check p hash pm x
local notation "Mock" => publicShow p hash pm cyclic pol
local notation "Done" => (fun (z : Port.End Ch S) l =>
  (fun r => (r,targets pol l)) <$> finish (exit (Prod.fst z)) (Prod.fst (Prod.snd z)))
local notation "Delay" => Tree.delayed (Mixed.sign p x pol) Mixed.grant Mock Done
local notation "F" => forget p pm pol
local notation "val_" => (fun z : B × Ledger L Raw => (Prod.fst z,inputs (successful p x pol (Prod.snd z))))
local notation "Keys" => (fun (j : Ledger L Raw) => inputs (successful p x pol j))

noncomputable def simulateShow : Simulation L N D k Raw :=
  fun m i t => (fun r => ((Ch).visible r.1,r.2)) <$> Mock m (i,t)

local notation "Exec" => Code.run Server V (simulateShow p hash pm cyclic pol) finish

def Related (f : Controller → Run) (g : (Ch).Continue n S) :=
  ∀ (z : (Ch).State n S) (l : List (Item L Raw)) (j : Ledger L Raw),
    Keys j = targets pol l →
      val_ <$> Exec (f (F z)) z.table j = Delay (g z) l

theorem done (z : (Ch).State n S) (l : List (Item L Raw)) (j : Ledger L Raw)
    (h : Keys j = targets pol l) :
    val_ <$> Exec (.done (exit z.mem)) z.table j = Done z.out l := by
  simp only [Code.run,Functor.map_map,Port.State.out]
  simp only [h]

theorem act_law (f : Controller → Run) (g : (Ch).Continue n S)
    (ih : Related p hash pm cyclic x pol exit finish f g) (z : (Ch).State n S)
    (l : List (Item L Raw)) (j : Ledger L Raw) (h : Keys j = targets pol l)
    (hear : (Ch).Answer → S) (a : (Ch).Ask n) :
    val_ <$> Exec (act p pm pol exit (F z) hear f a) z.table j =
      Delay (Port.act z hear g a) l := by
  classical
  have ready : ∀ m, ((Ch).admit m ∧ (Ch).ready m) ↔ allowed p pm pol m :=
    fun m => and_iff_right trivial
  cases a with
  | skip => exact ih {z with mem := hear .skipped} l j h
  | issue m =>
    by_cases empty : z.cap.issues = 0
    · simp only [act,forget,Port.act,empty,ite_true]
      rw [← ih _ l j h]; rfl
    · simp only [act,forget,Port.act,empty,ite_false,ite_true,Code.run,
        Tree.delayed,publicStep,bind_assoc,pure_bind,map_bind,Mixed.sign,bind_map_left]
      apply bind_congr
      intro d
      rw [← ih _ _ _ (next p x pol m d l j h)]
      rfl
  | reserve i m =>
    by_cases unused : z.openSlots i = none ∧ z.closed i = none
    · rw [Port.act,dite_eq_left unused,act,ite_eq_left (show
        (F z).openSlots i = none ∧ (F z).closed i = none from unused)]
      by_cases good : allowed p pm pol m
      · simp only [ite_eq_left good,ite_eq_left ((ready m).mpr good),Code.run,map_bind,Tree.delayed]
        apply bind_congr
        intro b
        cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> rw [← ih _ l j h] <;> rfl
      · simp only [ite_eq_right good,ite_eq_right (mt (ready m).mp good)]
        rw [← ih _ l j h]; rfl
    · rw [Port.act,dite_eq_right unused,act,ite_eq_right (show
        ¬ ((F z).openSlots i = none ∧ (F z).closed i = none) from unused)]
      rw [← ih _ l j h]; rfl
  | lookup a =>
    by_cases empty : z.cap.reads = 0
    · simp only [act,forget,Port.act,empty,ite_true]
      rw [← ih _ l j h]; rfl
    · simp only [act,forget,Port.act,empty,ite_false,Code.run,map_bind,Tree.delayed]
      apply bind_congr
      intro y
      rw [← ih _ l j h]; rfl
  | display i q =>
    by_cases empty : z.cap.shows = 0
    · simp only [act,forget,Port.act,empty,ite_true]
      rw [← ih _ l j h]; rfl
    · rw [Port.act]
      dsimp only
      rw [ite_eq_right empty]
      split
      · rename_i active
        simp only [act,forget,empty,ite_false,active]
        rw [← ih _ l j h]; rfl
      · rename_i m active
        by_cases ok : allowed p pm pol m
        · rw [ite_eq_left ((ready m).mpr ok)]
          simp only [act,forget,empty,ite_false,active,ite_eq_left ok,Tree.delayed,Code.run,
            simulateShow,bind_map_left,map_bind]
          apply bind_congr
          intro y
          rw [← ih _ l j h]; rfl
        · rw [ite_eq_right (mt (ready m).mp ok)]
          simp only [act,forget,empty,ite_false,active,ok]
          rw [← ih _ l j h]; rfl
  | corrupt i =>
    rw [Port.act]
    dsimp only
    split
    · rename_i active
      simp only [act,forget,active]
      rcases closed : z.closed i with (_|(_|r)) <;> dsimp only <;> rw [← ih _ l j h] <;> rfl
    · rename_i m active
      by_cases ok : 0 < z.cap.corruptions ∧ allowed p pm pol m
      · rw [ite_eq_left ⟨ok.1,(ready m).mpr ok.2⟩]
        simp only [act,forget,active]
        erw [ite_eq_left ok]
        simp only [Tree.delayed,Code.run,
          publicStep,bind_assoc,pure_bind,map_bind,Mixed.sign,bind_map_left]
        apply bind_congr
        intro d
        have hist := next p x pol m d l j h
        unfold coin at hist ⊢
        cases E : reply p x pol (m.2,d) with
        | none =>
          rw [E] at hist
          exact done p hash pm cyclic x pol exit finish z _ _ hist
        | some s =>
          rw [E] at hist
          dsimp only
          rw [← ih _ (m :: l) _ hist]; rfl
      · rw [ite_eq_right (fun k => ok ⟨k.1,(ready m).mp k.2⟩)]
        simp only [act,forget,active]
        erw [ite_eq_right ok,← ih _ l j h]; rfl

theorem projection (l : List (Instruction Ch (Query L N D k) n S)) (v : ℕ) :
    Related p hash pm cyclic x pol exit finish
      (compile p pm pol exit l v) (Instruction.render V l v) := by
  induction l generalizing v with
  | nil =>
    intro z l j h
    rw [compile,Instruction.render,Tree.delayed]
    exact done p hash pm cyclic x pol exit finish z l j h
  | cons a xs ih =>
    intro z l j h
    cases a with
    | ordinary a =>
      rw [compile,Instruction.render,Code.run,map_bind,Tree.delayed]
      apply bind_congr
      intro u
      exact act_law p hash pm cyclic x pol exit finish _ _ (ih v) z l j h _ _
    | ask pick hear =>
      rw [compile,Instruction.render,Code.run,map_bind,Tree.delayed]
      apply bind_congr
      intro u
      simp only [forget]
      cases he : Instruction.admitCheck z.cap v u.1 with
      | none =>
        exact ih v {z with mem := hear u.2 none} l j h
      | some q =>
        dsimp only
        rw [Code.run,map_bind,Tree.delayed]
        apply bind_congr
        intro y
        exact ih (v-1) {z with mem := hear u.2 (some y.1),table := y.2,cap := Instruction.debit z.cap} l j h

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
