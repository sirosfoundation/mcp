-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReport
import DeviceBinding.SharpVecReplayOnline

/-! Three public projections of the same replay and the same prefix.
Each forwards only the calls made by the original signing phase. -/

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Honest.Online
open Socket.Credential.SharpVec (Evidence)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg St Nonce : Type} (p : Config L N D) (hash : Digest L N D)
  (x : BLSScalar) (policy : Honest.Policy L Msg)

abbrev Run (L N D : ℕ) (Msg Nonce : Type) := (Log L Msg × Nonce × Replay.Saved L N D) × ℕ
abbrev Original (L N D : ℕ) (Msg Nonce : Type) := Log L Msg × Nonce × Replay.Decor L N D
abbrev Provider (L N D : ℕ) (Msg A : Type) :=
  Config L N D → OracleComp (SignerSpec L Msg) (Option A)

def credentialOut : Option (Report L N) → Option (Honest.Credential L)
  | some (.credential w _) => some w
  | _ => none

def exceptionalOut : Option (Report L N) → Option (Evidence BLSScalar L)
  | some (.exceptional e) => some e
  | _ => none

def relationOut : Option (Report L N) → Option Opening
  | some (.relation e) => some e
  | _ => none

def forged (z : Option (Honest.Credential L) × Log L Msg) : Prop :=
  match z.1 with
  | some w => FreshPair p x z.2 w
  | none => False

def exceptional (z : Option (Evidence BLSScalar L) × Log L Msg) : Prop :=
  match z.1 with
  | some e => p.bases.tests p.issuer e
  | none => False

def related (z : Option Opening × Log L Msg) : Prop :=
  match z.1 with
  | some e => PedTest p e
  | none => False

/-- An exact decomposition, since the report constructors are disjoint. -/
theorem win_split {T : Type} (run : ProbComp T)
    (out : T → Option (Report L N)) (log : T → Log L Msg) :
    Pr{let z ← run}[Wins p x (log z) (out z)] =
      Pr{let z ← run}[forged p x (credentialOut (out z),log z)] +
      Pr{let z ← run}[exceptional p (exceptionalOut (out z),log z)] +
      Pr{let z ← run}[related p (relationOut (out z),log z)] := by
  let a := fun z => Wins p x (log z) (out z)
  let b := fun z => forged p x (credentialOut (out z),log z)
  let c := fun z => exceptional p (exceptionalOut (out z),log z)
  let d := fun z => related p (relationOut (out z),log z)
  have f : (fun z => a z ∧ b z) = b := by
    funext z
    apply propext
    unfold a b
    cases out z with
    | none => simp [Wins,credentialOut,forged]
    | some r => cases r <;> simp [Wins,credentialOut,forged]
  have g : (fun z => (a z ∧ ¬ b z) ∧ c z) = c := by
    funext z
    apply propext
    unfold a b c
    cases out z with
    | none => simp [Wins,credentialOut,forged,exceptionalOut,exceptional]
    | some r => cases r <;> simp [Wins,credentialOut,forged,exceptionalOut,exceptional]
  have h : (fun z => (a z ∧ ¬ b z) ∧ ¬ c z) = d := by
    funext z
    apply propext
    unfold a b c d
    cases out z with
    | none => simp [Wins,credentialOut,forged,exceptionalOut,exceptional,relationOut,related]
    | some r =>
      cases r <;> simp [Wins,credentialOut,forged,exceptionalOut,exceptional,relationOut,related]
  change Pr{let z ← run}[a z] = Pr{let z ← run}[b z] +
    Pr{let z ← run}[c z] + Pr{let z ← run}[d z]
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not run a b, f,
    prEvent_eq_prEvent_and_add_prEvent_and_not run (fun z => a z ∧ ¬ b z) c,g,h,add_assoc]

variable [DecidableEq (Address L N D)] (client : Client L N D Msg St)
  [SampleableType Nonce] (encode : Nonce → PluginNonce)
  (P : Config L N D → St → Nonce → Replay.Prover L N D) (q₂ : ℕ) (limit : Option ℕ)

local notation "I" => start p x policy client
local notation "R" => Replay.play p hash I encode (P p) q₂ limit

noncomputable def reporter {A : Type} (select : Option (Report L N) → Option A) :
    Provider L N D Msg A :=
  Replay.reporting hash client encode P q₂ limit
    (fun params n r => select (submit params (encode n) hash r))

local notation "C" => reporter hash client encode P q₂ limit

theorem reporter_law {A : Type} (select : Option (Report L N) → Option A) :
    challenge p x policy (C select) =
      (fun r => (select (submit p (encode r.1.2.1) hash r.1.2.2),r.1.1)) <$> R :=
  Replay.reporting_law p hash x policy client encode P q₂ limit _

theorem reporter_calls (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
    {A : Type} (select : Option (Report L N) → Option A) :
    IsQueryBoundP (C select p) (fun u => u.isRight = true) s :=
  Replay.reporting_calls p hash client encode P q₂ limit _ s hs

noncomputable def reductions : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy (C credentialOut)}[forged p x z] +
  Pr{let z ← challenge p x policy (C exceptionalOut)}[exceptional p z] +
  Pr{let z ← challenge p x policy (C relationOut)}[related p z]

theorem reductions_eq :
    Pr{let r ← R}[Wins p x r.1.1 (submit p (encode r.1.2.1) hash r.1.2.2)] =
      reductions p hash x policy client encode P q₂ limit := by
  unfold reductions
  rw [reporter_law,reporter_law,reporter_law,prEvent_map,prEvent_map,prEvent_map]
  exact win_split p x R (fun r => submit p (encode r.1.2.1) hash r.1.2.2) (fun r => r.1.1)

end DeviceBinding.SharpVec.Keyed
