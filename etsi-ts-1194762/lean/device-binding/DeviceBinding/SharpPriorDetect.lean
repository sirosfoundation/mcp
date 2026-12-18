-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorContact
import DeviceBinding.SharpPriorExtra
import DeviceBinding.SharpPrivacyCharge

/-! A released packet reads the same prior cells in the two-request
issuer view and its public projection. This test needs no admission
or success premise. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}

theorem detects (hash : Digest) (z : Common.View Raw) :
    Touched hash z ↔ Privacy.Exact.contact z.1.params z.1.request hash z.1.initial
      (projection z) := by
  rcases z with ⟨e,(_|⟨n,v⟩)⟩
  · simp [Touched,projection,Privacy.refusal,Privacy.Exact.contact]
  · have addresses (o : Packet) :
        readQueries e.params e.request n hash o = Replay.key e.params e.request n hash o := by
      funext t
      fin_cases t <;> rfl
    change _ ↔ Privacy.Exact.contact e.params e.request hash e.initial (Privacy.released n v)
    rw [Privacy.Exact.release]
    simp only [Privacy.Occupied,Privacy.keys_agree,addresses,Option.isSome_iff_ne_none]
    constructor
    · rintro ⟨n',v',o,eq,ho,hit⟩
      change some (n,v) = some (n',v') at eq
      cases Option.some.inj eq
      exact ⟨o,ho,hit⟩
    · rintro ⟨o,ho,hit⟩
      exact ⟨n,v,o,rfl,ho,hit⟩

theorem at_key (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Common.Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Honest.Table) (side : Bool)
    [DecidableEq Address] {z}
    (hz : z ∈ support (Common.real p d hash cyclic x policy i j nonce initial side)) :
    Touched hash z ↔ Privacy.Exact.contact p d hash initial (projection z) := by
  rw [Common.real,support_map] at hz
  obtain ⟨u,_,rfl⟩ := hz
  exact detects hash (Common.publish p d hash x policy initial u)

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
