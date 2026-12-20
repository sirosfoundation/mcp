-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayDecision
import Socket.Credential.Decoration
import Socket.Credential.ReplayTrace

/-! First-accepting replay with the unfiltered original. The prover hands
back only a packet. The extended program reads the three replies in the
same table before the public checks. No signing state, key exponent or
private log is an input to replay. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

abbrev Table := Cache Address FieldWord
abbrev Prover := OracleComp (ProverSpec Address FieldWord) Packet
abbrev Saved := Decor × Option Siblings
abbrev Raw := (Decor × Words) × Option (Decor × (∀ i, Proofs i))

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
variable [DecidableEq Address] (σ : Table) (P : Prover) (q : ℕ)
local notation "V" => setting p d n hash

def augmented : OracleComp (ProverSpec Address FieldWord) Decor :=
  Decoration.append (key p d n hash) P

omit [DecidableEq Address] in
theorem calls (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (augmented p d n hash P) (· matches .inr _) (q + 3) := by
  refine isQueryBoundP_bind ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp bound) (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := FieldWord) (key p d n hash o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

noncomputable def original : ProbComp Decor :=
  Decoration.original (key p d n hash) σ P

noncomputable def full : ProbComp (Raw × ℕ) :=
  Trace.replay (V) slots (q+3) (simulateQ (cacheFirst σ) (augmented p d n hash P))

def keep (r : Raw) : Saved :=
  (r.1.1,r.2.map fun t => siblings t.2)

noncomputable def trial : ProbComp (Saved × ℕ) :=
  (fun r => (keep r.1,r.2)) <$> full p d n hash σ P q

local notation "A" => augmented p d n hash P
local notation "R" => full p d n hash σ P q
local notation "T" => trial p d n hash σ P q

theorem full_law (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    (fun r => Trace.fromLive σ (V) r.1.1) <$> R =ᵈ
      (fun z => (z,z.2)) <$> original p d n hash σ P := by
  have law := Trace.original_law (V) slots σ A (q+3)
    (isQueryBoundP_cacheFirst σ A (q+3)
      ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p d n hash P q bound)))
  rw [augmented, Decoration.append_law (V) _ (hash_key p d n hash)] at law
  exact law

/-- All outcomes, including failed keyed checks or replay, retain the
packet and the live verifier's actual replies, even on a prior hit. -/
theorem original_law (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    (fun r => r.1.1) <$> T =ᵈ original p d n hash σ P := by
  have law := (full_law p d n hash σ P q bound).map Prod.fst
  have e : (fun a : Decor => a) <$> original p d n hash σ P = original p d n hash σ P :=
    id_map _
  simp only [trial,Functor.map_map,keep,Trace.fromLive,e] at law ⊢
  exact law

theorem cost : expRuns T ≤ (q : ℝ≥0∞) + 7 := by
  have X := FirstAccepting.extract_cost (V) slots 1 (mult p d n hash)
    (q+3) (simulateQ (cacheFirst σ) A)
  rw [← Trace.forget_law, expRuns_eq_expectedCalls] at X
  have h := Rewinding.expectedCalls_map_output Prod.snd R
  rw [expRuns_eq_expectedCalls,trial,Rewinding.expectedCalls_map_output]
  unfold full at h
  rw [h] at X
  exact X.trans (le_of_eq (by push_cast; ring))

end DeviceBinding.SharpDate.Replay
