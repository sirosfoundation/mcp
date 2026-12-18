-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecFirstMatch
import DeviceBinding.SharpVecReplayExact

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec
variable {L N D : ℕ} {Raw : Type}
    (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw)
    (i j : Holder L Raw) (a b : Entry L Raw) (side : Bool)
    (r : Draw p) [DecidableEq (Address L N D)] (prior : Table L N D)

local notation "W" => chosen i j a b side
local notation "P" => Replay.threeCalls p n hash cyclic W r

/-- On the honest client, reaching the end of the three replay searches
is equivalent to a certificate for the selected credential and the first
matching issued row. Even a later signature on the same pair is recovered
as presented, while attribution still chooses the earlier record. -/
theorem match_iff (left : Cleared p policy i) (right : Cleared p policy j)
    (ha : Logged p x policy i.raw i.point a) (hb : Logged p x policy j.raw j.point b)
    (ready : Ready p W x) (go : keep p W r.t r.rho = true)
    {z} (hz : z ∈ support (Replay.cappedTrial p n hash prior P 3 3)) :
    z.1.2.isSome = true ↔ FirstMatch p n hash x policy i j a b side r.rho z.1 := by
  constructor
  · intro h
    obtain ⟨s,got⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,native,valid,out⟩ := Replay.exact_report p n hash cyclic W r prior x ready go hz got
    refine ⟨s,got,native,?_,valid,firstRecord p x policy i j a b side left right ha hb⟩
    rw [Keyed.submit,got,Option.map_some,out]
  · rintro ⟨s,got,_⟩
    rw [got]
    rfl

end DeviceBinding.SharpVec.Honest.Online.Common
