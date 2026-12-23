import Applications.DatePm.Readers
import DeviceBinding.SharpPmRecovery

namespace Applications.BBSSharp
open DeviceBinding DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2
open DeviceBinding.SharpVec DeviceBinding.SharpVec.WithPm Socket Star Socket.Credential.Blocks
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

def linked : Family (frame p n hash pm) (DeviceBinding.DatePm.PairProof k) :=
  attach _ (Applications.DatePm.native p.date pm p.bases.pg)
    (fun o => (input p n hash o,o.packet.date,o.proof)) (fun _ _ => rfl)

theorem family_eq : linked p n hash pm = family p n hash pm := rfl

theorem sameRead (o : Submission L N D k) (s : DeviceBinding.DatePm.PairProof k) :
    (linked p n hash pm).read o s = (family p n hash pm).read o s := rfl
end
end Applications.BBSSharp
