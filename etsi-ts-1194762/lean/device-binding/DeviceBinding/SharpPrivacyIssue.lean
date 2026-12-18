-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyObservation
import DeviceBinding.SharpHonestTrial

/-! The visible part of one actual raw issuance followed by the wallet.
The issuer sees the holder point and raw input. The presentation observer
has neither that interaction nor its log. It sees absence of a nonce on
refusal, the sampled nonce on any later abort, the packet if released,
the real decision when invoked, and the final table in every case. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Policy Trial Entry Table Result Setup Admissible)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

abbrev PublicTrial := Option PluginNonce × Result × Option Bool

def view (z : Trial Raw) : PublicTrial :=
  (z.nonce,z.result,Honest.decision p d hash x z)

def refusal : PublicTrial := (none,(none,start),none)

def released (n : PluginNonce) (z : Full) : PublicTrial :=
  (some n,z.1.2,z.2)

def project (n : PluginNonce) (z : Result) : PublicTrial :=
  (some n,z,z.1.map (verify p d n hash (Honest.total z.2) x))

theorem view_recorded (a : Entry Raw) (n : PluginNonce) :
    view p d hash x ∘ Honest.recorded a n = project p d hash x n := by
  funext z
  unfold view Honest.recorded Honest.decision project
  rcases z with ⟨o,t⟩
  cases o <;> rfl

theorem refusal_iff (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (e : BLSScalar) :
    Honest.issue p x policy m pk e = none ↔ x + e = 0 := by
  have E := Honest.refused p x (pk,v) e
  rw [or_iff_left ok.numerator] at E
  cases s : Honest.sign p x (pk,v) e <;>
    simp [Honest.issue,Honest.request_eq p d x policy m pk h v setup ok,s,← E]

def joined (next : PluginNonce → ProbComp Full) : ProbComp PublicTrial := do
  let n ← nonce
  released n <$> next n

def onCoin (next : PluginNonce → ProbComp Full) (b : BLSScalar) : ProbComp PublicTrial :=
  if b = 0 then pure (refusal start) else joined nonce next

variable [DecidableEq Address]

/-- Every issuer draw is retained here, including declined attempts. -/
noncomputable def attempt (e : BLSScalar) : ProbComp (Trial Raw) :=
  match Honest.issue p x policy m pk e with
  | none => pure (Honest.stopped start)
  | some a => Honest.afterIssue p d hash cyclic h nonce start a

theorem trial_eq :
    Honest.trial p d hash cyclic x policy m pk h nonce start =
      ($ᵗ BLSScalar) >>= attempt p d hash cyclic x policy m pk h nonce start := rfl

theorem release_eq (w : Credential) (n : PluginNonce) :
    released n <$> observed p d n hash cyclic w x start =
      project p d hash x n <$> Honest.threeRead p d n hash cyclic w start := by
  rw [observed,Functor.map_map,← forget,Functor.map_map]
  rfl

theorem after_eq (a : Entry Raw) :
    view p d hash x <$> Honest.afterIssue p d hash cyclic h nonce start a =
      joined nonce (fun n =>
        observed p d n hash cyclic (Honest.credential h a.input a.reply) x start) := by
  rw [Honest.afterIssue,map_bind,joined]
  apply bind_congr
  intro n
  rw [release_eq,Functor.map_map]
  change (view p d hash x ∘ Honest.recorded a n) <$> _ = _
  rw [view_recorded]

/-- The signer has a uniform exponent and the unique refusing value
is hidden from the observer. The fresh public simulation pays exactly
the same refusal probability and stops before nonce generation. -/
noncomputable def simulateTrial : ProbComp PublicTrial :=
  ($ᵗ BLSScalar) >>= onCoin nonce (fun _ => none)
    (fun n => simulateFull p d n hash cyclic (fun _ => none))

local notation "Empty" => (fun _ : Address => (none : Option FieldWord))

theorem attempt_law (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (e : BLSScalar) :
    view p d hash x <$> attempt p d hash cyclic x policy m pk h nonce Empty e =ᵈ
      onCoin nonce Empty (fun n => simulateFull p d n hash cyclic Empty) (x + e) := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  unfold attempt onCoin
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (E.mp hs),map_pure]
    exact EvalDistEq.rfl
  | some a =>
    have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    rw [ite_eq_right H,after_eq]
    exact EvalDistEq.bind_right _ fun n =>
      (full_privacy p d n hash cyclic _ x ready).map (released n)

theorem public_trial (setup : Setup p x) (ok : Admissible p d policy m pk h v) :
    view p d hash x <$> Honest.trial p d hash cyclic x policy m pk h nonce Empty =ᵈ
      simulateTrial p d hash cyclic nonce := by
  rw [trial_eq,map_bind]
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft x)
    (onCoin nonce Empty (fun n => simulateFull p d n hash cyclic Empty)))
  exact EvalDistEq.bind_right _ fun e => attempt_law p d hash cyclic x policy m pk h v nonce setup ok e

/-- Two distinct raw records, encoded values and holder points are
allowed. This is the presentation observer's marginal only. -/
theorem two_inputs (m' : Raw) (pk' : BlsG1) (h' v' : BLSScalar)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') :
    view p d hash x <$> Honest.trial p d hash cyclic x policy m pk h nonce Empty =ᵈ
      view p d hash x <$> Honest.trial p d hash cyclic x policy m' pk' h' nonce Empty :=
  (public_trial p d hash cyclic x policy m pk h v nonce setup ok).trans
    (public_trial p d hash cyclic x policy m' pk' h' v' nonce setup ok').symm

end DeviceBinding.SharpDate.Privacy
