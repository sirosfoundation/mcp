-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacySampled

/-! Give the observer the actual sampled issuer scalar in addition to
the full presentation and decision. The simulator still receives just
the public issuer point and the fixed public rules. The two real plans
can differ, and their signing inputs and logs are erased. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

namespace Sampled

theorem retain_draw {A B : Type} (draw : ProbComp A) (f g : A → ProbComp B)
    (eps : ℝ≥0∞) (bound : ∀ a, tv (f a) (g a) ≤ eps) :
    tv (draw >>= fun a => Prod.mk a <$> f a)
       (draw >>= fun a => Prod.mk a <$> g a) ≤ eps := by
  refine (weighted _ _ _ _ (fun _ => eps) ?_).trans ?_
  · intro a _
    exact (Independent.distance_map (Prod.mk a) _ _).trans (bound a)
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
variable [DecidableEq Address]

noncomputable def keyReal : ProbComp (BLSScalarˣ × Published) :=
  (fun z => (z.1,fromClient s R z)) <$> R.sampled (R.holderClient (plan s i))

noncomputable def keySimulated : ProbComp (BLSScalarˣ × Published) := do
  let k ← Honest.Online.keys
  Prod.mk k <$> simulateAt s R (R.parameters k).issuer

theorem keyReal_law :
    keyReal s R i =
      (Honest.Online.keys >>= fun k => Prod.mk k <$> realAt s R i k) := by
  have E := congrArg (fun q : ProbComp (BLSScalarˣ × Trial Raw) =>
    (fun z => (z.1,fromTrial s R z.1 z.2)) <$> q) (R.sampled_law (plan s i))
  simp only [Functor.map_map,map_bind] at E
  unfold realAt
  simp only [Functor.map_map]
  exact E

theorem forget_key :
    Prod.snd <$> keyReal s R i = real s R i ∧
    Prod.snd <$> keySimulated s R = simulated s R := by
  constructor
  · rw [keyReal,Functor.map_map]
    rfl
  · rw [keySimulated,simulated_law,map_bind]
    refine bind_congr fun k => ?_
    rw [Functor.map_map]
    exact id_map _

theorem key_privacy (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ limited s m p) :
    tv (keyReal s R i) (keySimulated s R) ≤ rate m := by
  rw [keyReal_law,keySimulated]
  refine retain_draw _ (realAt s R i) (fun k => simulateAt s R (R.parameters k).issuer)
    _ (fun k => ?_)
  obtain ⟨ok,cap⟩ := enough _ (R.installed k)
  exact per_key s R i m k ok cap

theorem key_two (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ good s R j p ∧ limited s m p) :
    tv (keyReal s R i) (keyReal s R j) ≤ rate m := by
  rw [keyReal_law,keyReal_law]
  refine retain_draw _ _ _ _ (fun k => ?_)
  obtain ⟨ok,ok',cap⟩ := enough _ (R.installed k)
  exact per_key_two s R i j m k ok ok' cap

theorem key_fresh (ok : ∀ p, R.Installed p → good s R i p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    keyReal s R i =ᵈ keySimulated s R :=
  eq_of_zero ((key_privacy s R i 0 fun p hp =>
    ⟨ok p hp,empty_limit s p (empty p hp)⟩).trans_eq rate_zero)

theorem key_fresh_two (ok : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    keyReal s R i =ᵈ keyReal s R j :=
  (key_fresh s R i (fun p hp => (ok p hp).1) empty).trans
    (key_fresh s R j (fun p hp => (ok p hp).2) empty).symm

end Sampled

end DeviceBinding.SharpDate.Privacy
