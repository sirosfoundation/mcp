-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Render

/-! Public compiler. The local memory has no cache, private ledger, pending
credential replies or external key. Its closed entries and messages are
obtained from the locally simulated service and authorized replies. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Local (L n : ℕ) (Raw S : Type) where
  openSlots : Fin n → Option (Item L Raw)
  closed : Fin n → Option (Option Signature)
  mem : S
  cap : Port.Caps

variable {L N D k n : ℕ} {S A Raw : Type}
    (p : Config L N D) (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)] (exit : S → A)
local notation "Ch" => channel p pm pol
local notation "Controller" => Local L n Raw S
local notation "Run" => Code L N D k Raw A

def forget (z : (Ch).State n S) : Controller := ⟨z.openSlots,z.closed,z.mem,z.cap⟩

open Classical in
noncomputable def act (z : Controller) (hear : (Ch).Answer → S)
    (cont : Controller → Run) : (Ch).Ask n → Run
  | .skip => cont {z with mem := hear .skipped}
  | .issue m =>
      if z.cap.issues = 0 then cont {z with mem := hear .unavailable}
      else
        let send := fun r => cont { z with
          mem := hear (.issued r),
          cap := {z.cap with issues := z.cap.issues - 1} }
        .sign m.2 send
  | .reserve i m =>
      if z.openSlots i = none ∧ z.closed i = none then
        let fail := cont {z with
          mem := hear (.registered false),closed := Function.update z.closed i (some none)}
        if allowed p pm pol m then
          .coins (Mixed.grant m) fun b => if b then
            cont {z with mem := hear (.registered true),openSlots := Function.update z.openSlots i (some m)}
          else fail
        else fail
      else cont {z with mem := hear .unavailable}
  | .lookup a =>
      if z.cap.reads = 0 then cont {z with mem := hear .unavailable}
      else .lookup a fun r => cont {z with mem := hear (.value r), cap := {z.cap with reads := z.cap.reads - 1}}
  | .display i q =>
      if z.cap.shows = 0 then cont {z with mem := hear .unavailable}
      else
        let cap := {z.cap with shows := z.cap.shows - 1}
        let drop := cont {z with mem := hear .unavailable,cap := cap}
        match z.openSlots i with
        | none => drop
        | some m =>
          if allowed p pm pol m then
            .display m q fun r => cont {z with mem := hear (.shown r),cap := cap}
          else drop
  | .corrupt i =>
      let deny := cont {z with mem := hear .unavailable}
      match z.openSlots i with
      | none =>
        match z.closed i with
        | some (some r) => cont {z with mem := hear (.secret r)}
        | _ => deny
      | some m =>
        if 0 < z.cap.corruptions ∧ allowed p pm pol m then
          .sign m.2 fun r => match r with
          | none => .done (exit z.mem)
          | some s => cont {z with
              mem := hear (.secret s),cap := {z.cap with corruptions := z.cap.corruptions - 1},
              openSlots := Function.update z.openSlots i none,
              closed := Function.update z.closed i (some (some s))}
        else deny

noncomputable def compile :
    List (Instruction Ch (Query L N D k) n S) → ℕ → Controller → Run
  | [], _, z => .done (exit z.mem)
  | .ordinary a :: l, v, z =>
    .coins (a.choose z.mem) fun u =>
      let y := Instruction.restrictRead z.cap v u.1 (a.hear u.2)
      act p pm pol exit z y.2 (compile l v) y.1
  | .ask pick hear :: l, v, z =>
    .coins (pick z.mem) fun u =>
      match Instruction.admitCheck z.cap v u.1 with
      | none => compile l v {z with mem := hear u.2 none}
      | some q =>
        .verify q fun b =>
          compile l (v-1) {z with mem := hear u.2 (some b),cap := Instruction.debit z.cap}

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
