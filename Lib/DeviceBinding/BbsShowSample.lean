-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDrawSigner
import DeviceBinding.G1SampleAdaptive
import DeviceBinding.TripleObserved
import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.BbsDatePmGrowth

/-! The auxiliary input is derived from one public successful reply and the input sent.
No read of the signing log is used. Refusals carry no new sample. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Sample := IssuerSample BlsG1

def fromReply (sg : SigGens BlsG1 6) (d : BLSScalar) (m : Record)
    (reply : Option (BlsG1 × BLSScalar)) : Option Sample :=
  reply.bind fun y => if nz : y.1 ≠ 0 then
    some (IssuerSample.ofSignature sg d m ⟨y.1,nz⟩ y.2) else none

theorem sample_of_success (sg : SigGens BlsG1 6) (d x : BLSScalar) (m : Record)
    (a : BlsG1) (c : BLSScalar) (ok : SigEq sg d x m a c) :
    ∃ aux, fromReply sg d m (some (a,c)) = some aux ∧ aux.Valid x := by
  refine ⟨IssuerSample.ofSignature sg d m ⟨a,ok.1⟩ c,?_,
    IssuerSample.ofSignature_valid _ _ _ _ _ _ ok⟩
  simp [fromReply,ok.1]

theorem no_reply (sg : SigGens BlsG1 6) (d : BLSScalar) (m : Record) :
    fromReply sg d m none = none := rfl

end DeviceBinding.BbsShows
