-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiLimits

/-! A bounded, adaptive mixed service. Only a public observation is
delivered to the requester. The table and credential vault are private.
A slot is reserved once, including on refusal. A cached disclosure can
be read again even when the corruption budget has reached zero. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal

structure Port where
  Message : Type
  Signature : Type
  Address : Type
  Word : Type
  Nonce : Type
  Table : Type
  Delivery : Type
  Notice : Type
  admit : Message → Prop
  ready : Message → Prop
  read : Address → Table → ProbComp (Word × Table)
  visible : Delivery → Notice

namespace Port
variable (P : Port)
inductive Ask (n : ℕ) where
  | issue (m : P.Message)
  | reserve (i : Fin n) (m : P.Message)
  | lookup (a : P.Address)
  | display (i : Fin n) (q : P.Nonce)
  | corrupt (i : Fin n)
  | skip

inductive Answer where
  | issued (s : Option P.Signature)
  | registered (ok : Bool)
  | value (w : P.Word)
  | shown (d : P.Notice)
  | secret (r : P.Signature)
  | unavailable
  | skipped

structure Step (n : ℕ) (S : Type) where
  choose : S → ProbComp (P.Ask n × S)
  hear : S → P.Answer → S

structure Caps where
  issues : ℕ
  corruptions : ℕ
  reads : ℕ
  shows : ℕ

abbrev Trail := List (P.Nonce × P.Table × Option (P.Delivery × P.Table))
abbrev End (S : Type) := S × P.Table × P.Trail
abbrev Script (n : ℕ) (S : Type) (a : Roster n P.Message) :=
  Tree n P.Message P.Signature (P.Nonce × P.Table) (P.Delivery × P.Table) (P.End S) a

structure State (n : ℕ) (S : Type) where
  openSlots : Roster n P.Message
  closed : Fin n → Option (Option P.Signature)
  mem : S
  table : P.Table
  trail : P.Trail
  cap : Caps

variable {P} {n : ℕ} {S : Type}

def State.out (z : P.State n S) : P.End S := (z.mem,z.table,z.trail)

def start (P : Port) (n : ℕ) (s : S) (t : P.Table) (c : Caps) : P.State n S :=
  ⟨fun _ => none,fun _ => none,s,t,[],c⟩

abbrev Continue (P : Port) (n : ℕ) (S : Type) :=
  (z : P.State n S) → P.Script n S z.openSlots

open Classical in
noncomputable def act (z : P.State n S) (hear : P.Answer → S) (cont : P.Continue n S) :
    P.Ask n → P.Script n S z.openSlots
  | .skip => cont {z with mem := hear .skipped}
  | .issue m =>
      if z.cap.issues = 0 then cont {z with mem := hear .unavailable}
      else
        let send := fun r => cont { z with
          mem := hear (.issued r),
          cap := {z.cap with issues := z.cap.issues - 1} }
        if P.admit m then .issue m send else send none
  | .reserve i m =>
      if used : z.openSlots i = none ∧ z.closed i = none then
        let fail := cont {z with
          mem := hear (.registered false),
          closed := Function.update z.closed i (some none)}
        if P.admit m ∧ P.ready m then
          .enroll i m used.1
            (cont {z with
              mem := hear (.registered true),
              openSlots := Function.update z.openSlots i (some m)}) fail
        else fail
      else cont {z with mem := hear .unavailable}
  | .lookup h =>
      if z.cap.reads = 0 then cont {z with mem := hear .unavailable}
      else .toss (P.read h z.table) fun r =>
        cont {z with
          mem := hear (.value r.1), table := r.2,
          cap := {z.cap with reads := z.cap.reads - 1}}
  | .display i q =>
      let trail := fun r => (q,z.table,r) :: z.trail
      if z.cap.shows = 0 then cont {z with mem := hear .unavailable, trail := trail none}
      else
        let cap := {z.cap with shows := z.cap.shows - 1}
        let skip := cont {z with mem := hear .unavailable, trail := trail none, cap := cap}
        match active : z.openSlots i with
        | none => skip
        | some m =>
          if P.admit m ∧ P.ready m then
            .show i m active (q,z.table) fun r =>
              cont {z with
                mem := hear (.shown (P.visible r.1)), table := r.2,
                trail := trail (some r), cap := cap}
          else skip
  | .corrupt i =>
      let deny := cont {z with mem := hear .unavailable}
      match active : z.openSlots i with
      | none =>
        match z.closed i with
        | some (some r) => cont {z with mem := hear (.secret r)}
        | _ => deny
      | some m =>
        if 0 < z.cap.corruptions ∧ (P.admit m ∧ P.ready m) then
          .reveal i m active z.out fun r =>
            cont { z with
              mem := hear (.secret r),
              cap := {z.cap with corruptions := z.cap.corruptions - 1},
              openSlots := Function.update z.openSlots i none,
              closed := Function.update z.closed i (some (some r)) }
        else deny

noncomputable def compile : List (P.Step n S) → P.Continue n S
  | [], z => .done z.out
  | x :: xs, z =>
      .toss (x.choose z.mem) (fun u => act z (x.hear u.2) (compile xs) u.1)

end Port
end Socket.Credential.MultiUser
