import Applications.DatePm.Readers
import DeviceBinding.BbsFamilyRecovery

/-! Discharge the native family obligation without using the BBS authentication proof. -/
namespace Applications.BBS
open DeviceBinding DeviceBinding.AcceptedTranscript DeviceBinding.BbsDatePm
open Socket Socket.Credential Star OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "X" => socket (C.ports pair) C.check C.pg
  (C.bbs pair sample key sign nd) (C.plugins pair)
local notation "disc" => (fun z : Decorated (Packet L N k Msg) =>
  BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X C.encode C.admits disc

theorem memberChecks : Blocks.MemberChecks (Y) := by
  intro j o t _ h
  have m := Applications.DatePm.wordQualified C.date C.pm C.pg
  fin_cases j
  · exact m 0 (C.dateView o.1) (o.1.dateProof,o.2 1) t h
  · exact m 1 (C.pmView o.1) (o.1.pmProof,o.2 2) t h

theorem installation : Blocks.PairCore (Y) ∧ Blocks.MemberChecks (Y) ∧ Blocks.Wiring (Y) :=
  ⟨C.credentialPart pair sample key sign nd,memberChecks C pair sample key sign nd,
    C.wiringPart pair sample key sign nd⟩
end Applications.BBS
