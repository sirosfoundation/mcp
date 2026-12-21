-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Public

/-! Syntactic query bounds include every branch, including refusal,
budget denial and terminal fallback. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k n : ℕ} {S A Raw : Type}
    (p : Config L N D) (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)] (exit : S → A)
local notation "Ch" => channel p pm pol
local notation "Controller" => Local L n Raw S
local notation "Run" => Code L N D k Raw A

def safe (v : ℕ) (f : Controller → Run) :=
  ∀ z, Code.budget (f z) (z.cap.issues + z.cap.corruptions) v

theorem act_safe (v : ℕ) (z : Controller) (hear : (Ch).Answer → S)
    (f : Controller → Run) (ih : safe v f) (a : (Ch).Ask n) :
    Code.budget (act p pm pol exit z hear f a) (z.cap.issues + z.cap.corruptions) v := by
  cases a with
  | skip => exact ih _
  | issue m =>
    rw [act]
    split
    · exact ih _
    · dsimp only
      rw [Code.budget]
      refine ⟨by omega,fun r => ?_⟩
      rw [show z.cap.issues + z.cap.corruptions - 1 = z.cap.issues - 1 + z.cap.corruptions by omega]
      exact ih _
  | reserve i m =>
    rw [act]
    split
    · dsimp only
      split
      · rw [Code.budget]
        intro b
        split <;> exact ih _
      · exact ih _
    · exact ih _
  | lookup a =>
    rw [act]
    split
    · exact ih _
    · rw [Code.budget]; exact fun _ => ih _
  | display i q =>
    rw [act]
    split
    · exact ih _
    · dsimp only
      split
      · exact ih _
      · split
        · rw [Code.budget]; exact fun _ => ih _
        · exact ih _
  | corrupt i =>
    rw [act]
    dsimp only
    split
    · split <;> exact ih _
    · split
      · rw [Code.budget]
        refine ⟨by omega,?_⟩
        rintro (_|r)
        · exact trivial
        · rw [show z.cap.issues + z.cap.corruptions - 1 = z.cap.issues + (z.cap.corruptions - 1) by omega]
          exact ih _
      · exact ih _

theorem compile_safe (l : List (Instruction Ch (Query L N D k) n S)) (v : ℕ) :
    safe v (compile p pm pol exit l v) := by
  induction l generalizing v with
  | nil => exact fun _ => trivial
  | cons a l ih =>
    intro z
    cases a with
    | ordinary a =>
      rw [compile,Code.budget]
      intro u
      exact act_safe p pm pol exit v z _ _ (ih v) _
    | ask pick hear =>
      rw [compile,Code.budget]
      intro u
      split
      · exact ih v _
      · rename_i q he
        rw [Code.budget]
        refine ⟨?_,fun b => ih (v-1) _⟩
        unfold Instruction.admitCheck at he
        split at he <;> first | contradiction | omega

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
