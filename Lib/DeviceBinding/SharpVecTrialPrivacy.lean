-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecPrior
import DeviceBinding.SharpVecTrial

/-! The single-request presentation marginal of the real raw trial.
The public observer sees the optional nonce, packet, decision and
final table. The holder point, signing input and log remain private.
The empty-table simulator receives the ordered disclosed values. -/

namespace DeviceBinding.SharpVec.Privacy.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
open Honest (Policy Trial Entry Table Result Setup Admissible)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (m : Fin L → Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table L N D)

abbrev PublicTrial (L N D : ℕ) := Option PluginNonce × Result L N D × Option Bool

def view (z : Trial L N D Raw) : PublicTrial L N D :=
  (z.nonce,z.result,Honest.decision p hash x z)

def refusal : PublicTrial L N D := (none,(none,start),none)

def released (n : PluginNonce) (z : Full L N D) : PublicTrial L N D :=
  (some n,z.1.2,z.2)

def project (n : PluginNonce) (z : Result L N D) : PublicTrial L N D :=
  (some n,z,z.1.map (verify p n hash (Honest.total z.2) x))

def seen : Fin D → BLSScalar := (policy.encode ∘ m) ∘ p.layout.rev

theorem view_recorded (a : Entry L Raw) (n : PluginNonce) :
    view p hash x ∘ Honest.recorded a n = project p hash x n := by
  funext z
  unfold view Honest.recorded Honest.decision project
  rcases z with ⟨o,t⟩
  cases o <;> rfl

def joined (next : PluginNonce → ProbComp (Full L N D)) : ProbComp (PublicTrial L N D) := do
  let n ← nonce
  released n <$> next n

def onCoin (next : PluginNonce → ProbComp (Full L N D)) (b : BLSScalar) :
    ProbComp (PublicTrial L N D) :=
  if b = 0 then pure (refusal start) else joined nonce next

variable [DecidableEq (Address L N D)]
local notation "Empty" => (fun _ : Address L N D => (none : Option FieldWord))

theorem release_eq (w : Honest.Credential L) (n : PluginNonce) :
    released n <$> observed p n hash cyclic w x start =
      project p hash x n <$> Honest.threeRead p n hash cyclic w start := by
  rw [observed,Functor.map_map,← forget,Functor.map_map]
  rfl

theorem after_eq (a : Entry L Raw) :
    view p hash x <$> Honest.afterIssue p hash cyclic h nonce start a =
      joined nonce (fun n =>
        observed p n hash cyclic (Honest.credential h a.input a.reply) x start) := by
  rw [Honest.afterIssue,map_bind,joined]
  apply bind_congr
  intro n
  rw [release_eq,Functor.map_map]
  change (view p hash x ∘ Honest.recorded a n) <$> _ = _
  rw [view_recorded]

noncomputable def simulateTrial (disclosures : Fin D → BLSScalar) : ProbComp (PublicTrial L N D) :=
  ($ᵗ BLSScalar) >>= onCoin nonce Empty (fun n => simulateFull p n hash cyclic Empty disclosures)

theorem public_trial (setup : Setup p x) (ok : Admissible p policy m pk h) :
    view p hash x <$> Honest.trial p hash cyclic x policy m pk h nonce Empty =ᵈ
      simulateTrial p hash cyclic nonce (seen p policy m) := by
  rw [Honest.trial,map_bind]
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft x)
    (onCoin nonce Empty (fun n => simulateFull p n hash cyclic Empty (seen p policy m))))
  apply EvalDistEq.bind_right
  intro e
  have E := Honest.issue_iff p x policy m pk h setup ok e
  rw [show (Equiv.addLeft x) e = x + e from rfl, onCoin]
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (E.mp hs)]
    exact EvalDistEq.rfl
  | some a =>
    obtain ⟨input,ready⟩ := Honest.ready_of_issue p x policy m pk h setup ok e hs
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    simp only [ite_eq_right H,after_eq]
    have showSeen : revealed p (Honest.credential h a.input a.reply) = seen p policy m := by
      rw [input]
      rfl
    refine EvalDistEq.bind_right _ fun n => ?_
    have law := full_privacy p n hash cyclic _ x ready
    rw [showSeen] at law
    exact law.map (released n)

theorem two_inputs (m' : Fin L → Raw) (pk' : BlsG1) (h' : BLSScalar)
    (setup : Setup p x) (ok : Admissible p policy m pk h)
    (ok' : Admissible p policy m' pk' h') (same : seen p policy m = seen p policy m') :
    view p hash x <$> Honest.trial p hash cyclic x policy m pk h nonce start =ᵈ
      view p hash x <$> Honest.trial p hash cyclic x policy m' pk' h' nonce start := by
  simp only [Honest.trial,map_bind]
  apply EvalDistEq.bind_right
  intro e
  have first := Honest.issue_iff p x policy m pk h setup ok e
  have second := Honest.issue_iff p x policy m' pk' h' setup ok' e
  by_cases stop : x + e = 0
  · rw [first.mpr stop,second.mpr stop]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (first.not.mpr stop)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (second.not.mpr stop)
  obtain ⟨ea,ra⟩ := Honest.ready_of_issue p x policy m pk h setup ok e ha
  obtain ⟨eb,rb⟩ := Honest.ready_of_issue p x policy m' pk' h' setup ok' e hb
  have matchSeen : revealed p (Honest.credential h a.input a.reply) =
      revealed p (Honest.credential h' b.input b.reply) := by
    rw [ea,eb]
    exact same
  simp only [ha,hb,after_eq]
  exact EvalDistEq.bind_right _ fun n =>
    (full_two p n hash cyclic start _ x _ ra rb matchSeen).map (released n)

end DeviceBinding.SharpVec.Privacy.Single
