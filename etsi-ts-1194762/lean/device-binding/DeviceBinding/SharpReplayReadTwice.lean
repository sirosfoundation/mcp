-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayIssuerRow
import DeviceBinding.SharpPrefixReads
import DeviceBinding.SharpPrivacyIssuerRead

/-! Two genuine DATE lookup calls, one occupied address. The second
reply repeats the first and no other part of the table changes. -/

namespace DeviceBinding.SharpDate.Profile.Lookups.Twice
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest
open OracleComp OracleSpec Privacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32) (p : Parameters)

def path : ListAt := fun u =>
  [IssuerRow.addr b hash old u,IssuerRow.addr b hash old u]

local notation "L" => path b hash old
local notation "A" => IssuerRow.addr b hash old p

theorem length : (L p).length = 2 := rfl

variable [DecidableEq Address]

theorem distinct : (L p).toFinset.card = 1 := by simp [path]

theorem two_calls :
    read L p = (do
      let first ← (roStep A).run (fun _ => none)
      let second ← (roStep A).run first.2
      pure ([first.1,second.1],second.2)) := by
  simp only [read,path,go,pure_bind,bind_assoc]

theorem read_eq :
    read L p = (fun a => ([a.1,a.1],a.2)) <$> IssuerRow.read b hash old p := by
  rw [two_calls,IssuerRow.read,IssuerRow.addr,Honest.Online.Warm.fresh]
  simp only [bind_assoc,pure_bind,Row.reread,map_bind,map_pure]

theorem read_law :
    read L p =ᵈ (fun a => ([a.1,a.1],a.2)) <$> IssuerRow.read b hash old p := by
  rw [read_eq]

end DeviceBinding.SharpDate.Profile.Lookups.Twice
