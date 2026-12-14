-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointTrials

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open SharedShaReplay.FourEntry.PublicFour.FieldCells
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

variable {limbs n L k : Nat} {State : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : template.nonce.size = 32)

local notation "Prefix" => setup base bp2 key pol sign pre
local notation "At(" x ")" => atSetup base template cred x
local notation "Req(" x ")" => requestAt template cred x
local notation "Key(" x ")" => installed base bp2 key template cred x
local notation "RunWallet(" x ")" => wallet (Record.state x) Req(x)
local notation "Client(" x ")" => client (profile := profile) (At(x)) date pm pairing bp2
  (pure ()) (fun _ => Key(x)) (fun _ => view (Record.domain x)) (ConfiguredBbsSigningKey.publicKey (Key(x)))
  key.point nondegenerate G Req(x) RunWallet(x)
local notation "Verified" => (fun x : Record L State => Result (At(x)) date pm)
local notation "Transcript" => Saved Verified
local notation "Accept(" z ")" => score (profile := profile) (At(Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" z ")" => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" z ")" => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Prod.snd (Sigma.snd z))
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

local notation "Messages" => (fun z : Transcript => Payload(z))
local notation "Frames" => (fun z : Transcript => Frame(z))
local notation "Scores" => (fun z : Transcript => Accept(z))
local notation "Devices" => selected Joined Frames
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits

/-! Examples allocate one eighth of each total to direct pre-nonce SHA
and one eighth to issuing (one request per 32 units, at most four SHA
per request). Subtract the setup and verification charges from the
remainder to get the actual wallet allowance. The examples concern the
physical loss only. A prior-hit term still has to be added separately. -/

def walletAllowance (profile : Profile) (slots cap : ℕ) :=
  cap - ((4 + cap/8 + (cap/32)*4) + (slots + 19 + nativePaQueries profile))

theorem allowance_total (slots cap : ℕ) (size : slots ≤ 65536) (room : 2^20 ≤ cap) :
    (4 + cap/8 + (cap/32)*4) +
      (walletAllowance profile slots cap + (slots + 19 + nativePaQueries profile)) = cap := by
  cases profile <;> unfold walletAllowance <;> simp only [nativePaQueries] <;> omega

variable {d m : ℕ} (C : Cover d) (number : Coordinate d ≃ Fin m)
def TrialBudget {A : Type} (P : OracleComp RawSHA A) (msg : A → Fin 3 → ByteArray)
    (dev : A → DeviceFrame) (Q : ℕ) : Prop :=
  ∀ (c : Words m) (i : Fin 3) (w : BindingDigest),
    IsQueryBoundP (checkedAddresses (scalarAddresses msg P C number c i w))
      (fun _ => True) (2*Q+3) ∧
    IsQueryBoundP (checkedAddresses (deviceAddresses dev P C number c w))
      (fun _ => True) (2*Q+3)

theorem example_reads (cap : ℕ) (room : 2^20 ≤ cap) (size : limbs * base.transfer.reps ≤ 65536)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) (cap/8))
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) (cap/32))
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) 4)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True)
      (walletAllowance profile (limbs * base.transfer.reps) cap)) :
    IsQueryBoundP Joined (fun _ => True) cap ∧ TrialBudget C number Joined Messages Devices (cap) := by
  have bound := joined_budget base date pm pairing bp2 profile key pol sign pre nondegenerate
    G template cred wallet view _ _ _ _ early issues cost late
  rw [allowance_total profile _ _ size room] at bound
  exact ⟨bound,trial_reads Joined cap bound Messages Devices C number⟩

theorem joined_example_40 (small : limbs ≤ 65536) (size : limbs * base.transfer.reps ≤ 65536)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) (2^37))
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) (2^35))
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) 4)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True)
      (walletAllowance profile (limbs * base.transfer.reps) (2^40))) :
    IsQueryBoundP Joined (fun _ => True) (2^40) ∧ TrialBudget C number Joined Messages Devices (2^40) ∧
    Occupancy.physicalLoss Config (2^40) (2^150 - 1) (2^150 - 1) ≤ 1 / 2^64 := by
  obtain ⟨full,trials⟩ := example_reads base date pm pairing bp2 profile key pol sign pre
    nondegenerate G template cred wallet view width C number (2^40) (by decide)
    size early issues cost late
  exact ⟨full,trials,Occupancy.physicalLoss_40 Config small le_rfl⟩

theorem joined_example_64 (small : limbs ≤ 65536) (size : limbs * base.transfer.reps ≤ 65536)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) (2^61))
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) (2^59))
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) 4)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True)
      (walletAllowance profile (limbs * base.transfer.reps) (2^64))) :
    IsQueryBoundP Joined (fun _ => True) (2^64) ∧ TrialBudget C number Joined Messages Devices (2^64) ∧
    Occupancy.physicalLoss Config (2^64) (2^162 - 1) (2^162 - 1) ≤ 1 / 2^28 := by
  obtain ⟨full,trials⟩ := example_reads base date pm pairing bp2 profile key pol sign pre
    nondegenerate G template cred wallet view width C number (2^64) (by decide)
    size early issues cost late
  exact ⟨full,trials,Occupancy.physicalLoss_64 Config small le_rfl⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
