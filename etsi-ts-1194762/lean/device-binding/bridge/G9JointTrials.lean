-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointRetabling
import DeviceBinding.G9WireExampleCosts
import DeviceBinding.G9DeviceAliasWire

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

/-- Both failure and success frames in the dependent output type carry a
registered tail. The total selector always selects a reachable frame. -/
theorem joined_registered (z : Transcript) : Alias.Registered (Devices z).tail :=
  deviceFrame_registered _ date pm _ width (representative Joined z).val.2.2

private theorem checked_budget (M : OracleComp RawSHA (ByteArray × ByteArray)) (Q : ℕ)
    (budget : IsQueryBoundP M (fun _ => True) (2*Q+1)) :
    IsQueryBoundP (checkedAddresses M) (fun _ => True) (2*Q+3) := by
  rw [show 2*Q+3 = (2*Q+1) + (1+(1+0)) by omega]
  exact isQueryBoundP_bind budget fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
      isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
        isQueryBoundP_pure _ _ 0

/-- Count both full programs (including issuance on each), the seed
lookup and the final two comparison reads. Overridden reads can only
lower the actual number sent to the outside table. -/
theorem trial_reads {A : Type} (P : OracleComp RawSHA A) (Q : ℕ)
    (budget : IsQueryBoundP P (fun _ => True) Q)
    (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
    {d m : ℕ} (C : Cover d) (number : Coordinate d ≃ Fin m)
    (c : Words m) (i : Fin 3) (w : BindingDigest) :
    IsQueryBoundP (checkedAddresses (scalarAddresses msg P C number c i w))
      (fun _ => True) (2*Q+3) ∧
    IsQueryBoundP (checkedAddresses (deviceAddresses dev P C number c w))
      (fun _ => True) (2*Q+3) := by
  constructor <;> apply checked_budget <;> rw [show 2*Q+1 = Q + (1+(Q+0)) by omega]
  all_goals
    exact isQueryBoundP_bind (trialPort_budget P _ _ budget) fun _ _ =>
      isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
        isQueryBoundP_bind (trialPort_budget P _ _ budget) fun _ _ => isQueryBoundP_pure _ _ 0

variable {d m : ℕ} (C : Cover d) (number : Coordinate d ≃ Fin m)
variable (h s b q : ℕ)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) h)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s)
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True) q)

local notation "PostCost" => (q + (limbs * base.transfer.reps + 19 + nativePaQueries profile))
local notation "Total" => ((4+h+s*b) + PostCost)
local notation "Budget" => joined_budget base date pm pairing bp2 profile key pol sign pre nondegenerate
  G template cred wallet view h s b q early issues cost late

include early issues cost late

/-- Actual joint trials. The cover is chosen before the random outside
table. There is no exclusion for a replay touching an issuance read. -/
theorem joined_trials (K : Finset ByteArray)
    (covers : scalarTrialKeys Messages Joined C number ∪ deviceTrialKeys Devices Joined C number ⊆ K)
    (c : Words m) (i : Fin 3) (w : BindingDigest) :
    (IsQueryBoundP (checkedAddresses (scalarAddresses Messages Joined C number c i w))
      (fun _ => True) (2*Total+3) ∧
    IsQueryBoundP (checkedAddresses (deviceAddresses Devices Joined C number c w))
      (fun _ => True) (2*Total+3)) ∧
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[
      scalarTrial Messages Joined (PublicFour.sha C number (extend K t) c) i w] ≤ scalarBirthday Total ∧
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[
      aliasTrial Devices Joined (PublicFour.sha C number (extend K t) c) w] ≤ scalarBirthday Total := by
  exact ⟨trial_reads Joined Total Budget Messages Devices C number c i w,
    scalarTrial_bound Messages Joined C number Budget K
      (Finset.Subset.trans Finset.subset_union_left covers) c i w,
    aliasTrial_bound Devices Joined C number Budget K
      (Finset.Subset.trans Finset.subset_union_right covers) c w⟩

/-- The selected word in a joint search is adaptive. Charge the actual
collision and alias events via the cutoffs, not a fresh uniform-word
assumption. The total includes the prefix even in these two reductions. -/
theorem joined_collision_alias (K : Finset ByteArray)
    (covers : scalarTrialKeys Messages Joined C number ∪ deviceTrialKeys Devices Joined C number ⊆ K)
    (sel : ∀ t, Selection C (extend K t) Devices) (cutScalar cutAlias : ℕ) :
    let E := do
      let t ← $ᵗ (↥K → BindingDigest)
      let z ← joint C number (extend K t) Messages Devices (sel t) Joined Scores
      pure (t,z)
    Pr{let tz ← E}[ScalarCollision C number (extend K tz.1) Messages tz.2] ≤
      Occupancy.pivotLoss Total (cutScalar + 1) + 3 * Occupancy.trialLoss Total cutScalar ∧
    Pr{let tz ← E}[DeviceAlias C number (extend K tz.1) Devices tz.2] ≤
      Occupancy.pivotLoss Total (cutAlias + 1) + Occupancy.trialLoss Total cutAlias := by
  exact ⟨scalarCollision_bound Messages Joined C number Budget K
      (Finset.Subset.trans Finset.subset_union_left covers) Devices sel Scores cutScalar,
    deviceAlias_bound Devices Joined C number
      (joined_registered base date pm pairing bp2 profile key pol sign pre nondegenerate G
        template cred wallet view width) Budget K
      (Finset.Subset.trans Finset.subset_union_right covers) Messages sel Scores cutAlias⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
