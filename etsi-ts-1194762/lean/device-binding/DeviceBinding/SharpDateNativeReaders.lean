-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateReaderReuse

/-! Equality of the actual DATE readers at equal native inputs. Only the
common local input is fixed. The issuer, front, digest and nonce are free
to differ. Replay must establish its own premises within each system. -/

namespace DeviceBinding.SharpDate.ReaderReuse
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L M D : ℕ} {Msg Raw GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (b : BbsDate.Config L 1 Msg) (c : PSDate.Config M 1 D Raw)
    (x : BbsDate.Packet L 1 Msg) (y : PSDate.Packet M 1 D Raw)
    (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet) (s : Replay.Siblings)
local notation "T" => Front.dateView (front p d n hash o.points)

/-- Compare success and failure evidence for every supplied sibling.
There is no premise about a credential proof or its verification. -/
theorem three_native
    (bd : b.date = d) (cd : c.date = d) (bp : b.pg = p.pg) (cp : c.pg = p.pg)
    (bx : (b.dateView x).commitment = (T).commitment)
    (cy : (c.dateView y).commitment = (T).commitment)
    (ba : x.dateProof = o.date) (ca : y.dateProof = o.date) :
    (b.plugin e).extract (b.dateView x) x.dateProof s.date =
      Keyed.plugin p d n hash o s 0 ∧
    c.plugin.extract (c.dateView y) y.dateProof s.date =
      Keyed.plugin p d n hash o s 0 := by
  constructor
  · change (b.date.extract b.pg (b.dateView x) x.dateProof s.date : Result) =
      d.extract p.pg T o.date s.date
    rw [bd,bp,ba]
    exact (native d p.pg (b.dateView x) T bx o.date s.date).1
  · change (c.date.extract c.pg (c.dateView y) y.dateProof s.date : Result) =
      d.extract p.pg T o.date s.date
    rw [cd,cp,ca]
    exact (native d p.pg (c.dateView y) T cy o.date s.date).1

end DeviceBinding.SharpDate.ReaderReuse
