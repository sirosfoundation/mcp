-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSampleLaw

/-! Retain the actual pre-nonce state and cache on the scoring side.
Neither the successful log nor the signing secret becomes input to
the prover or its replay. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online
open ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


abbrev Full (Raw St N : Type) := (St × Table) × Trial Raw N
abbrev Plain (Raw St N : Type) := (St × Table) × View Raw N

variable {Raw St N : Type} (R : Registration Raw) (V : Strategy Raw St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)
    (k : BLSScalarˣ)
local notation "p" => R.parameters k
local notation "pre" => start (p) k (R.policy (p)) V.client
local notation "d" => V.request (p)
local notation "enc" => V.nonce (p)
local notation "prv" => V.prover (p)

noncomputable def playAt : ProbComp (Full Raw St N) := do
  let (st,σ,log) ← pre
  let n ← $ᵗ N
  let c := enc n
  let P := prv st n
  let result := match limit with
    | none => Replay.trial (p) (d) c V.hash σ P q₂
    | some t => Replay.cappedTrial (p) (d) c V.hash σ P q₂ t
  (fun r => ((st,σ),((k,log,n,r.1),r.2))) <$> result

noncomputable def originalAt : ProbComp (Plain Raw St N) := do
  let (st,σ,log) ← pre
  let n ← $ᵗ N
  (fun z => ((st,σ),k,log,n,z)) <$> Replay.original (p) (d) (enc n) V.hash σ (prv st n)

noncomputable def full := keys >>= playAt R V q₂ limit
noncomputable def plain := keys >>= originalAt R V

def contact (z : Plain Raw St N) : Prop :=
  let q := R.parameters z.2.1
  let n := V.nonce q z.2.2.2.1
  let o := z.2.2.2.2
  Replay.Accepted q (V.request q) n V.hash z.2.1 o ∧
    ¬ Replay.Fresh q (V.request q) n V.hash z.1.2 o.1

end DeviceBinding.SharpDate.Keyed.Sample.Recorded
