-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorAuditRate
import DeviceBinding.SharpPriorClient

/-! Price the private sibling-return event using only the actual
observable history after two attempts. The three queried cells are
tested against the initial table. The nonce law is arbitrary. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Replay.HonestRun (hitRate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {Raw : Type}

def FreshView (hash : Digest) (z : View Raw) : Prop :=
  match z.2 with
  | none => False
  | some (n,u) => Fresh z.1.params z.1.request n hash z.1.initial u.1

theorem scaled_bind {A B C : Type} (src : ProbComp A) (f : A → ProbComp B)
    (g : A → ProbComp C) (left : B → Prop) (right : C → Prop) (c : ℝ≥0∞)
    (law : ∀ a, Pr{let z ← f a}[left z] = Pr{let z ← g a}[right z] * c) :
    Pr{let z ← src >>= f}[left z] = Pr{let z ← src >>= g}[right z] * c := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [law a,mul_assoc]

private theorem scale_both {A B C : Type} (src : ProbComp A)
    (f : A → ProbComp B) (g : A → ProbComp C)
    (done fresh : B → Prop) (observed : C → Prop) (c : ℝ≥0∞)
    (law : ∀ a,
      Pr{let z ← f a}[done z] = Pr{let z ← f a}[fresh z] * c ∧
      Pr{let z ← f a}[done z] = Pr{let z ← g a}[observed z] * c) :
    Pr{let z ← src >>= f}[done z] = Pr{let z ← src >>= f}[fresh z] * c ∧
    Pr{let z ← src >>= f}[done z] = Pr{let z ← src >>= g}[observed z] * c :=
  ⟨scaled_bind src f f done fresh c (fun a => (law a).1),
    scaled_bind src f g done observed c (fun a => (law a).2)⟩

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) [DecidableEq Address]
    (setup : Setup p x) (left : Cleared p d policy i) (right : Cleared p d policy j)
    (side : Bool)

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "Actual" => auditReal p d hash cyclic x policy i j nonce initial side
local notation "Plain" => Common.real p d hash cyclic x policy i j nonce initial side

include setup left right

private theorem both_rates :
    Pr{let z ← Actual}[Complete z] =
      Pr{let z ← Actual}[FreshView hash z.1] * hitRate ∧
    Pr{let z ← Actual}[Complete z] = Pr{let z ← Plain}[FreshView hash z] * hitRate := by
  rw [auditReal_law,Common.real_law]
  refine scale_both _ _ _ _ _ _ _ fun e => ?_
  refine scale_both _ _ _ _ _ _ _ fun f => ?_
  by_cases stop : I e = none ∨ J f = none
  · rw [audit_refused p d hash cyclic x policy i j nonce initial side e f stop,
      Common.refusal p d hash cyclic x policy i j nonce initial side e f stop]
    simp [Complete,FreshView]
  obtain ⟨le,ri⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp le
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ri
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  have ready : Ready p d (choose (signedRow i a) (signedRow j b) side) x := by
    cases side
    · exact wi
    · exact wj
  rw [audit_issued p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,
    Common.both p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj]
  refine scale_both _ _ _ _ _ _ _ fun n => ?_
  simp only [prEvent_map]
  exact ⟨audit_only_rate p d n hash cyclic _ initial x ready,
    observed_rate p d n hash cyclic _ initial x ready⟩

theorem audit_rate :
    Pr{let z ← Actual}[Complete z] =
      Pr{let z ← Actual}[FreshView hash z.1] * hitRate :=
  (both_rates p d hash cyclic x policy i j nonce initial setup left right side).1

theorem real_rate :
    Pr{let z ← Actual}[Complete z] = Pr{let z ← Plain}[FreshView hash z] * hitRate :=
  (both_rates p d hash cyclic x policy i j nonce initial setup left right side).2

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
