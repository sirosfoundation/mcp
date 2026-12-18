-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplayPass
import DeviceBinding.SharpKeyedSelection
import DeviceBinding.SharpCommonPair

/-! When two logged issuer inputs coincide, the selected credential is
still recovered exactly. The ordered scan chooses the first row for either
presenter, even if the second row has a different signing reply. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (x : BLSScalar) (policy : Policy Raw)
    (i j : Holder Raw) (a b : Entry Raw) (side : Bool)
    (left : AlignedRow p d x policy i a) (right : AlignedRow p d x policy j b)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) [DecidableEq Address]
local notation "W" => choose (signedRow i a) (signedRow j b) side

include left right in
theorem audit_duplicate (duplicate : a.input = b.input)
    {z} (hz : z ∈ support (audited p d n hash cyclic W)) {u}
    (hu : z.2.1 = some u) (good : u.2 ≠ none) :
    Passed (Privacy.scored p d n hash x z.1) ∧
    z.2.2 = 4 ∧ retain p d n hash z.1.2 = some u.1 ∧
    Keyed.Selection.AtRow p d n hash x policy [a,b] u a ∧
    ∃ rho, Keyed.submit p d n hash u = some (.credential W rho) := by
  have ready : Ready p d W x := by
    cases side
    · exact left.valid
    · exact right.valid
  have key : Keyed.subject p W = a.input := by
    cases side
    · exact left.key
    · exact right.key.trans duplicate.symm
  obtain ⟨frame,got⟩ :=
    audited_exact p d n hash cyclic W x ready policy a left.logged key hz hu good
  have count := audited_count p d n hash cyclic W x ready hz
  have reads := (audited_reads p d n hash cyclic W x ready hz).1
  rw [hu] at count reads
  exact ⟨audited_passed p d n hash cyclic W x ready hz hu,count,reads,
    Keyed.Selection.extend p d n hash x policy a [] [b] u (by simp [inputs]) frame,got⟩

end DeviceBinding.SharpDate.Honest.Online.Common
