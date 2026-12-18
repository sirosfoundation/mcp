-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedLog
import DeviceBinding.SharpReplayOnline
import DeviceBinding.SharpHonestForward

/-! Transport on an unfiltered experiment. Keep the actual signing client
and the replay algorithm separate so that the same accounting works with
a bounded replay. The full provider event includes two equations, a tested
Pedersen relation, or a fresh holder/value authentication. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

abbrev Run (Msg N : Type) := (Log Msg × N × Replay.Saved) × ℕ
abbrev Original (Msg N : Type) := Log Msg × N × Replay.Decor
abbrev ClientFor (Msg : Type) := Parameters → OracleComp (SignerSpec Msg) (Option Report)

variable {Msg N : Type} (p : Parameters) (d : Request) (hash : Digest)
    (x : BLSScalar) (policy : Honest.Policy Msg) (encode : N → PluginNonce)

def missing (r : Run Msg N) : Prop :=
  Replay.Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
  ¬ Replay.Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2

def missed (r : Run Msg N) : Prop :=
  Replay.Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
  ¬ Delivered p d (encode r.1.2.1) hash x policy r.1.1 r.1.2.2

def unsupported (z : Original Msg N) : Prop :=
  Replay.Accepted p d (encode z.2.1) hash x z.2.2 ∧
  ¬ Supported p d x policy z.1 z.2.2.1

def returned (r : Run Msg N) : Option Report × Log Msg :=
  (submit p d (encode r.1.2.1) hash r.1.2.2,r.1.1)

noncomputable def advantage (client : ClientFor Msg) : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy client}[Wins p x z.2 z.1]

/-- Every miss charges either the same run's missing siblings or an
actually winning submitted report. No conditioning on acceptance. -/
theorem accounting (nonzero : p.pg.Y1 ≠ 0)
    (run : ProbComp (Run Msg N)) (plain : ProbComp (Original Msg N))
    (client : ClientFor Msg) (err : ℝ≥0∞)
    (law : Replay.project <$> run =ᵈ plain)
    (history : ∀ r ∈ support run, ∀ a ∈ r.1.1, Honest.Logged p x policy a.raw a.input.1 a)
    (fee : Pr{let r ← run}[missing p d hash x encode r] ≤ err)
    (forward : challenge p x policy client = returned p d hash encode <$> run) :
    Pr{let r ← run}[missed p d hash x policy encode r] ≤ err + advantage p x policy client ∧
    Pr{let z ← plain}[unsupported p d hash x policy encode z] ≤ err + advantage p x policy client := by
  have fail : Pr{let r ← run}[missed p d hash x policy encode r] ≤ err + advantage p x policy client := by
    unfold advantage
    rw [forward,prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add fee le_rfl))
    rintro r hr ⟨ok,bad⟩
    by_cases found : Replay.Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2
    · exact .inr ((classify p d (encode r.1.2.1) hash x policy r.1.1 nonzero
        (history r hr) r.1.2.2 ok found).resolve_left bad)
    · exact .inl ⟨ok,found⟩
  refine ⟨fail,?_⟩
  rw [← law.prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_) fail
  rintro r ⟨ok,bad⟩
  exact ⟨ok,fun yes => bad (supports p d (encode r.1.2.1) hash x policy r.1.1 r.1.2.2 yes)⟩

end DeviceBinding.SharpDate.Keyed
