-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedReport
import DeviceBinding.SharpReplayWallet
import DeviceBinding.SharpDateNativeTest

/-! No assumption that the earlier commitment has a unique opening.
On honest answers with a common tape the two readers can be followed
through their actual computations, before any use of an issuer log. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) (x : BLSScalar)

local notation "A" => Replay.respond p d n hash cyclic w r
local notation "F" => front p d n hash (walletPoints p n w (Honest.Draw.t r) (Honest.Draw.rho r))

theorem exact_date (ok : Eligible p d w r.t r.rho x) (a b : Replay.Words)
    (compatible : (d.fs p.pg).TranscriptPair (F).dateView (A a).date (A b).date) :
    d.extract p.pg (F).dateView (A a).date (A b).date =
      .inl ([(w.value,r.rho)],(w.value.val,r.rho)) := by
  have ne : scalarAnswer (a 2) ≠ scalarAnswer (b 2) := by
    intro eq
    exact compatible.2.2.2 (congrArg ZMod.val eq)
  exact (honest_reader d p.pg (F).dateView cyclic (w.value,r.rho) r.tape
    (a 2) (b 2) ne rfl ok.lower ok.upper).2

/-- Sufficient equalities for a success of the deterministic report.
All the equalities below refer to the sibling outputs, with no premise
of hardness of the bases. -/
theorem report_of_reads (o : Packet) (s : Replay.Siblings)
    (cred : recovered p d n hash o s.validity s.holder = w)
    (rho : BLSScalar) (blind : opening (read o.validity s.validity) = rho)
    (r₁ : read o.validity s.validity 1 ≠ 0)
    (r₃ : read o.validity s.validity 2 ≠ 0)
    (date : d.extract p.pg (front p d n hash o.points).dateView o.date s.date =
      .inl ([(w.value,rho)],(w.value.val,rho))) :
    report p d n hash o s = .credential w rho := by
  let st := (front p d n hash o.points).statement
  have eq : core p d n hash o s =
      .inl (vector st o.validity s.validity o.holder s.holder) := by
    unfold core reader
    rw [ite_eq_right r₁,ite_eq_right r₃]
    rfl
  unfold report
  rw [eq,date]
  change compareOpenings (recovered p d n hash o s.validity s.holder)
    (opening (read o.validity s.validity)) (w.value,rho) = _
  rw [cred,blind,compareOpenings,ite_eq_left rfl]

end DeviceBinding.SharpDate.Keyed
