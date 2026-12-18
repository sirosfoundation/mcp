-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpKeyedExact
import DeviceBinding.SharpReplayFixture
import DeviceBinding.SharpHonestFixture

/-! The eligible honest client needs no security assumption to bound
failure to return exactly its own authentication, holder and opening.
This section fixes the successful issuer row and tape, and includes
all outcomes of running replay on the wallet's three actual queries. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Honest
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) (x : BLSScalar)

local notation "A" => Replay.respond p d n hash cyclic w r
local notation "F" => front p d n hash (walletPoints p n w (Honest.Draw.t r) (Honest.Draw.rho r))

variable [DecidableEq Address]
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "T" => Replay.trial p d n hash (fun _ => none) P 3

variable {Raw : Type} (policy : Policy Raw) (log : Online.Log Raw)

/-- A stronger scoring predicate for the honest application only. -/
def ExactDelivery (saved : Replay.Saved) : Prop :=
  Delivered p d n hash x policy log saved ∧
  submit p d n hash saved = some (.credential w r.rho)

theorem exact_iff (ok : Eligible p d w r.t r.rho x)
    (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (mem : subject p w ∈ Online.inputs log)
    {z} (hz : z ∈ support T) :
    ExactDelivery p d n hash w r x policy log z.1 ↔ Replay.Found p d n hash z.1.1 z.1.2 := by
  refine ⟨?_,honest_delivered p d n hash cyclic w r x _ ok policy log logged mem hz⟩
  rintro ⟨⟨s,_,_,_,got,native,_⟩,_⟩
  exact ⟨s,got,native⟩

theorem exact_bound (ok : Eligible p d w r.t r.rho x)
    (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (mem : subject p w ∈ Online.inputs log) :
    Pr{let z ← T}[¬ ExactDelivery p d n hash w r x policy log z.1] ≤ 9 * Replay.scalarFee := by
  have h := Replay.empty_missing p d n hash P 3 x (Replay.three_budget p d n hash cyclic w r)
  rw [Replay.factor_loss] at h
  norm_num only [Nat.cast_ofNat,show (3:ℝ≥0∞) + 6 = 9 by norm_num] at h
  exact (prEvent_mono_of_support _ _ _ (fun z hz fail =>
    ⟨Replay.three_pass p d n hash cyclic w r _ x ok _ hz,
      mt (exact_iff p d n hash cyclic w r x policy log ok logged mem hz).mpr fail⟩)).trans h

omit [DecidableEq Address] in
/-- A raw ledger entry supplies both lookup obligations once its holder
point and encoded value agree. -/
theorem single_row {a : Entry Raw} {m : Raw} {pk : BlsG1}
    (record : Logged p x policy m pk a) (input : a.input = subject p w) :
    (∀ b ∈ [a], Logged p x policy b.raw b.input.1 b) ∧
    subject p w ∈ Online.inputs [a] := by
  refine ⟨?_,List.mem_singleton.mpr input.symm⟩
  intro b mem
  rw [List.mem_singleton.mp mem,record.2.2.1,record.2.2.2.2.2.1]
  exact record

end DeviceBinding.SharpDate.Keyed
