-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonReplayPass
import DeviceBinding.SharpKeyedSelection

/-! Applying the same keyed scan to both real issuance records. The
holder point identifies the selected record even when the encodings agree.
The reader receives only the saved presentation and its three siblings. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (p : Parameters) (d : Request) (x : BLSScalar) (policy : Policy Raw)

structure AlignedRow (i : Holder Raw) (a : Entry Raw) : Prop where
  logged : Logged p x policy a.raw a.input.1 a
  raw : a.raw = i.raw
  point : a.input.1 = i.point
  key : Keyed.subject p (signedRow i a) = a.input
  valid : Ready p d (signedRow i a) x
  requested : request policy i.raw i.point = some a.input

theorem aligned_row (setup : Setup p x) (i : Holder Raw)
    (ok : Cleared p d policy i) (e : BLSScalar) {a : Entry Raw}
    (hi : issue p x policy i.raw i.point e = some a) : AlignedRow p d x policy i a := by
  obtain ⟨log,req,ready⟩ := row_ready p d x policy setup i ok e hi
  obtain ⟨v,hv⟩ := ok
  have point : a.input.1 = i.point := log.2.2.2.2.2.1
  refine ⟨?_,log.2.2.1,point,Prod.ext (hv.point.symm.trans point.symm) rfl,ready,req⟩
  rw [log.2.2.1,point]
  exact log

variable (i j : Holder Raw) (a b : Entry Raw) (side : Bool)
    (left : AlignedRow p d x policy i a) (right : AlignedRow p d x policy j b)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) [DecidableEq Address]
local notation "W" => choose (signedRow i a) (signedRow j b) side

include left right

omit [DecidableEq Address] in
theorem aligned_choice : AlignedRow p d x policy (if side then j else i) (if side then b else a) := by
  cases side
  · exact left
  · exact right

theorem audit_pair (distinct : i.point ≠ j.point)
    {z} (hz : z ∈ support (audited p d n hash cyclic W)) {u}
    (hu : z.2.1 = some u) (good : u.2 ≠ none) :
    Passed (Privacy.scored p d n hash x z.1) ∧
    z.2.2 = 4 ∧ retain p d n hash z.1.2 = some u.1 ∧
    Keyed.Selection.AtRow p d n hash x policy [a,b] u (if side then b else a) ∧
    ∃ rho, Keyed.submit p d n hash u = some (.credential W rho) := by
  have row := aligned_choice p d x policy i j a b side left right
  have eq : W = signedRow (if side then j else i) (if side then b else a) := by cases side <;> rfl
  have ready : Ready p d W x := eq.symm ▸ row.valid
  have key : Keyed.subject p W = ((if side then b else a)).input := (congrArg (Keyed.subject p) eq).trans row.key
  have diff : a.input.1 ≠ b.input.1 := by
    rw [left.point,right.point]
    exact distinct
  obtain ⟨frame,got⟩ := audited_exact p d n hash cyclic W x ready policy (if side then b else a) row.logged key hz hu good
  have count := audited_count p d n hash cyclic W x ready hz
  have reads := (audited_reads p d n hash cyclic W x ready hz).1
  rw [hu] at count reads
  exact ⟨audited_passed p d n hash cyclic W x ready hz hu,count,reads,
    Keyed.Selection.pair p d n hash x policy a b side u diff frame,got⟩

end DeviceBinding.SharpDate.Honest.Online.Common
