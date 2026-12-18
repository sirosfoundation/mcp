-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorRealRate
import DeviceBinding.SharpCommonGatedRate
import DeviceBinding.SharpPrivacyIssue

/-! Forget issuer evidence, keeping refusal, nonce, packet,
decision and final table. On the first presenter's branch a test
excluding refusal pays exactly for the extra signing attempt. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {Raw : Type}

def projection (z : View Raw) : Privacy.PublicTrial :=
  match z.2 with
  | none => Privacy.refusal z.1.initial
  | some (n,u) => Privacy.released n u

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) [DecidableEq Address]

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "C" => onCoins p d hash cyclic x policy i j nonce initial false

theorem extra (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    (test : Privacy.PublicTrial → Prop) (skip : ¬ test (Privacy.refusal initial)) :
    Pr{let z ← Common.real p d hash cyclic x policy i j nonce initial false}[test (projection z)] =
    Pr{let z ← Honest.trial p d hash cyclic x policy i.raw i.point i.scalar nonce initial}[
       test (Privacy.view p d hash x z)] * (1 - fee) := by
  obtain ⟨v,hv⟩ := right
  have reached : Pr{let f ← $ᵗ BLSScalar}[¬ J f = none] = 1 - fee := by
    rw [prEvent_not_eq_one_sub,issue_loss p d x policy j.raw j.point j.scalar v setup hv]
  rw [real_law,Privacy.trial_eq]
  refine scaled_bind _ _ _ _ _ _ fun e => ?_
  rw [mul_comm,← reached]
  refine gated_rate _ _ (fun f => ¬ J f = none) _ _ ?_ ?_
  · intro f good
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp good
    have eq : projection <$> C e f =
        Privacy.view p d hash x <$>
          Privacy.attempt p d hash cyclic x policy i.raw i.point i.scalar nonce initial e := by
      unfold Privacy.attempt
      cases ha : I e with
      | none =>
        rw [Common.refusal p d hash cyclic x policy i j nonce initial false e f (.inl ha),
          map_pure,map_pure]
        rfl
      | some a =>
        obtain ⟨_,ui,_⟩ := row_ready p d x policy setup i left e ha
        obtain ⟨_,uj,_⟩ := row_ready p d x policy setup j ⟨v,hv⟩ f hb
        rw [Common.both p d hash cyclic x policy i j nonce initial false e f a b ha hb ui uj,
          map_bind,Privacy.after_eq]
        simp only [Privacy.joined,Functor.map_map]
        rfl
    have h := congrArg (fun q : ProbComp Privacy.PublicTrial => Pr{let z ← q}[test z]) eq
    simpa only [prEvent_map] using h
  · intro f bad
    rw [Common.refusal p d hash cyclic x policy i j nonce initial false e f (.inr (not_not.mp bad))]
    simp [projection,evidence,skip]

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
