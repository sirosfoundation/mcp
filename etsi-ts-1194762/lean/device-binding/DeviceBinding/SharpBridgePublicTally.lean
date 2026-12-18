-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeVisibleWords
import DeviceBinding.SharpBridgeOccupancy
import DeviceBinding.SharpBridgeReportLift
import DeviceBinding.SharpBridgeTallyStep

/-! A public report containing the number of replay executions and
one bit for the return of all three siblings. Its law uses the three
original words and the ordered occupancy pattern only. The reader
emits the stop report on absence of either public input. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (limit : Option ℕ)

def tallyWith (rows : Option (Fin 3 → Option FieldWord)) (replies : Option Replay.Words) :
    ProbComp (ℕ × Bool) :=
  match rows,replies with
  | some old,some a => do
    let extra ← $ᵗ Replay.Words
    let bit ← bitAt limit old a
    pure (wordsAt limit old extra,bit)
  | _,_ => pure (1,false)

def publicTally (hash : Digest) (v : Ordinary Raw) : ProbComp (ℕ × Bool) :=
  tallyWith limit (priceInputs hash v) (visibleWords hash v)

theorem publicTally_fields {Other : Type} (hash : Digest) (v : Ordinary Raw)
    (w : Ordinary Other)
    (prior : priceInputs hash v = priceInputs hash w)
    (actual : visibleWords hash v = visibleWords hash w) :
    publicTally limit hash v = publicTally limit hash w := by
  rw [publicTally,publicTally,prior,actual]

def tallyFromBits (bits : Option (Fin 3 → Bool)) (replies : Option Replay.Words) :
    ProbComp (ℕ × Bool) :=
  tallyWith limit (bits.map fixedRows) replies

private theorem tally_pattern (old : Fin 3 → Option FieldWord) (a : Replay.Words) :
    tallyWith limit (some old) (some a) =ᵈ
      tallyWith limit (some (fixedRows (flags old))) (some a) := by
  have clear : (∀ i, fixedRows (flags old) i = none) ↔ ∀ i, old i = none := by
    refine forall_congr' fun i => ?_
    cases h : old i <;> simp [fixedRows,flags,h]
  have same : bitAt limit (fixedRows (flags old)) a = bitAt limit old a := by
    simp only [bitAt,clear]
  have cost : wordsAt limit old <$> ($ᵗ Replay.Words) =ᵈ
      wordsAt limit (fixedRows (flags old)) <$> ($ᵗ Replay.Words) := by
    cases limit with
    | none => exact fullCost_pattern old
    | some t =>
      have law := (fullCost_pattern old).map (fun c => min c (t+1))
      rw [Functor.map_map,Functor.map_map] at law
      exact law
  have joint := cost.bind_left (fun c => do
    let b ← bitAt limit old a
    pure (c,b))
  simpa only [tallyWith,same,bind_map_left] using joint

theorem publicTally_bits (hash : Digest) (v : Ordinary Raw) :
    publicTally limit hash v =ᵈ tallyFromBits limit (occupancy hash v) (visibleWords hash v) := by
  unfold publicTally tallyFromBits occupancy
  cases priceInputs hash v with
  | none => exact EvalDistEq.rfl
  | some old =>
    cases visibleWords hash v with
    | none => exact EvalDistEq.rfl
    | some a => exact tally_pattern limit old a

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (words : List FieldWord) (prior : Honest.Table) (σ : Signature)
    (k : BLSScalarˣ) (log : Online.Log Raw) (tag : Replay.Nonce32) (o : Replay.Decor)

local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "n" => Replay.nonce32 tag
local notation "Seen" => observe r (inspect r (R,((words,some σ),prior),k,log,tag,o))
local notation "Old" => (prior ∘ Replay.key (p) (d) (n) r.hash (Prod.fst o))
local notation "Refusal" => observe r (inspect r (R,((words,none),prior),k,log,tag,o))

theorem publicTally_signed :
    publicTally limit r.hash Seen =
      if live o.1 then (do
        let extra ← $ᵗ Replay.Words
        let bit ← bitAt limit Old o.2
        pure (wordsAt limit Old extra,bit))
      else pure (1,false) := by
  rw [publicTally,priceInputs_signed,visibleWords_signed]
  by_cases on : live o.1 <;> simp [on,tallyWith]

theorem publicTally_refusal :
    publicTally limit r.hash Refusal = pure (1,false) := rfl

end DeviceBinding.SharpDate.Bridge
