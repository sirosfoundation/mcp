import Applications.DatePm.Readers
import DeviceBinding.PSFamilyRecovery

namespace Applications.PS
open DeviceBinding DeviceBinding.AcceptedTranscript DeviceBinding.PSDatePm
open Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

/-- Even when one native sibling becomes available first, the corresponding
member implication applies to that original packet. -/
theorem memberChecks : Blocks.MemberChecks (C.pair e) := by
  intro j o t _ h
  have m := Applications.DatePm.wordQualified C.date C.pm C.pg
  fin_cases j
  · exact m 0 (C.dateView o.1) (o.1.dateProof,o.2 1) t h
  · exact m 1 (C.pmView o.1) (o.1.pmProof,o.2 2) t h

theorem installation : Blocks.PairCore (C.pair e) ∧ Blocks.MemberChecks (C.pair e) ∧
    Blocks.Wiring (C.pair e) :=
  ⟨C.credentialPart e,memberChecks C e,C.wiringPart e⟩
end Applications.PS
