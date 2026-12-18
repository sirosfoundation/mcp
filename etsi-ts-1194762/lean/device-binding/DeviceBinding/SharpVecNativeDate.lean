-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecFrame
import DeviceBinding.SharpDateNativeReaders

namespace DeviceBinding.SharpVec.Reuse
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open SharpDate.ReaderReuse (Result)
variable {L N D M K U W J : ℕ} {Msg Raw GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (b : BbsDate.Config M K Msg) (c : PSDate.Config U W J Raw)
    (x : BbsDate.Packet M K Msg) (y : PSDate.Packet U W J Raw)
    (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (o : Packet L N D) (s : Siblings L N)
local notation "T" => Front.dateView (front p n hash o.points o.disclosed)

/-- Keep DATE's public range and context after selecting the commitment.
The selection itself can come from a different slot in each credential. -/
def localDate {width : ℕ} (a : DateRangePortConfig width) : SharpDate.Request :=
  ⟨a.context,0,a.lo,a.hi,a.interval,a.bounds⟩

theorem call_at {K : ℕ} (d : DateRangePortConfig K)
    (pg : PedGens BlsG1) (v : DateRangePortStatement)
    (left right : SharpDate.DateProof) (same : localDate d = localDate p.date)
    (gens : pg = p.bases.pg) (commitment : v.commitment = (T).commitment) :
    (d.extract pg v left right : Result) =
      p.date.extract p.bases.pg T left right ∧
    ((d.fs pg).TranscriptPair v left right ↔
      (p.date.fs p.bases.pg).TranscriptPair T left right) ∧
    ∀ a : FieldWord, (d.fs pg).accepts v left (bbsScalarView a) =
      (p.date.fs p.bases.pg).accepts T left (bbsScalarView a) := by
  subst pg
  change ((localDate d).extract p.bases.pg v left right : Result) =
      (localDate p.date).extract p.bases.pg T left right ∧
    (((localDate d).fs p.bases.pg).TranscriptPair v left right ↔
      ((localDate p.date).fs p.bases.pg).TranscriptPair T left right) ∧
    ∀ a : FieldWord, ((localDate d).fs p.bases.pg).accepts v left (bbsScalarView a) =
      ((localDate p.date).fs p.bases.pg).accepts T left (bbsScalarView a)
  rw [same]
  exact SharpDate.ReaderReuse.native _ _ v T commitment left right

/-- All three actual readers agree, errors included. This equality
requires equal local proof inputs, not equal oracle addresses. Each
installation proves its own binding to the selected signed position. -/
theorem three_native
    (bd : localDate b.date = localDate p.date) (cd : localDate c.date = localDate p.date)
    (bp : b.pg = p.bases.pg) (cp : c.pg = p.bases.pg)
    (bx : (b.dateView x).commitment = (T).commitment)
    (cy : (c.dateView y).commitment = (T).commitment)
    (ba : x.dateProof = o.date) (ca : y.dateProof = o.date) :
    (b.plugin e).extract (b.dateView x) x.dateProof s.date =
      plugin p n hash o s 0 ∧
    c.plugin.extract (c.dateView y) y.dateProof s.date =
      plugin p n hash o s 0 := by
  constructor
  · change (b.date.extract b.pg (b.dateView x) x.dateProof s.date : Result) =
      p.date.extract p.bases.pg T o.date s.date
    rw [ba]
    exact (call_at p n hash o b.date _ _ o.date s.date bd bp bx).1
  · change (c.date.extract c.pg (c.dateView y) y.dateProof s.date : Result) =
      p.date.extract p.bases.pg T o.date s.date
    rw [ca]
    exact (call_at p n hash o c.date _ _ o.date s.date cd cp cy).1

end DeviceBinding.SharpVec.Reuse
