-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapture

/-! No contact with a former cache. Both the wallet queries and the
appended verifier queries are fixed by the wallet tape, including on
every counterfactual reply vector. Equality is at the prover-program
level before the fixed-tape reset policy is applied. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open OracleComp OracleSpec Socket.Credential

theorem collect_agree {m : ℕ} (q : Fin m → Address) (start prior : Table)
    (same : ∀ i, start (q i) = prior (q i)) :
    simulateQ (cacheFirst start) (WordReader.collect q) =
      simulateQ (cacheFirst prior) (WordReader.collect q) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [WordReader.collect,Star.seqFin,WordReader.ask,simulateQ_bind,
      simulateQ_pure,simulateQ_spec_query,cacheFirst,same]
    apply bind_congr
    intro x
    have eq := ih (fun i => q i.succ) (fun i => same i.succ)
    simp only [WordReader.collect,WordReader.ask] at eq
    rw [eq]

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)
    (start prior : Table)

local notation "Q" => queries p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "A" => Replay.augmented p d n hash P

theorem augmented_agree (same : ∀ i, start (Q i) = prior (Q i)) :
    simulateQ (cacheFirst start) A = simulateQ (cacheFirst prior) A := by
  simp only [Replay.augmented,Decoration.append,Replay.threeCalls,bind_assoc,
    pure_bind,Replay.respond_key,simulateQ_bind,simulateQ_pure,collect_agree Q start prior same]

variable [DecidableEq Address]

theorem full_agree (same : ∀ i, start (Q i) = prior (Q i)) :
    Replay.full p d n hash start P 3 = Replay.full p d n hash prior P 3 := by
  rw [Replay.full,Replay.full,augmented_agree p d n hash cyclic w r start prior same]

theorem trial_agree (same : ∀ i, start (Q i) = prior (Q i)) :
    Replay.trial p d n hash start P 3 = Replay.trial p d n hash prior P 3 := by
  rw [Replay.trial,Replay.trial,full_agree p d n hash cyclic w r start prior same]

theorem trial_fresh (fresh : ∀ i, start (Q i) = none) :
    Replay.trial p d n hash start P 3 =
      Replay.trial p d n hash (fun _ => none) P 3 :=
  trial_agree p d n hash cyclic w r start (fun _ => none) fresh

/-- Only the replay is transferred to empty. The wallet always retains
its real prior on both branches. -/
theorem capture_fresh (fresh : ∀ i, start (Q i) = none) :
    capture p d n hash cyclic w r start =
      if keep p w r.t r.rho then
        save p d n hash start <$> Replay.trial p d n hash (fun _ => none) P 3
      else pure ((none,start),none,0) := by
  rw [capture,trial_fresh p d n hash cyclic w r start fresh]


end DeviceBinding.SharpDate.Honest
