-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalSelection
import DeviceBinding.G9HeavyTables

/-! # Physical wire recovery at a fixed occupancy environment

The SHA function outside the replay coordinates and the SHAKE prefix words
use the same environment as the occupancy theorem. The raw prover, log
and wire setup can be instantiated separately at every environment.
No environment predicate participates in parsing or in the score.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type}
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

variable (G : ByteArray → Prefix128) (bits : base.transfer.bc ≤ 256)

open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork
open scoped Classical
noncomputable section

/-- The good-environment proof excludes heavy roots pointwise, independently
of how an adaptive prover picked its device message and tail. -/
theorem heavy_le_bad_environment {F : Finset ByteArray} {cfg : DeviceConfig}
    (fit : cfg.bits ≤ 256) (κ : ℕ) (env : Occupancy.Environment F)
    {b n : ℕ} {A : Type} (cover : Cover b) (number : Coordinate b ≃ Fin n)
    (dev : A → DeviceFrame) (scoreAt : A → Bool) (E : ProbComp (Response n A)) :
    Pr{let z ← E}[scoreAt z.1.2.1 = true ∧
      Heavy cover number (FieldCells.extend F env.1) dev {cfg with shake := joinedShake G env.2}
        (Occupancy.limit cfg κ) z] ≤
        (if ¬ Occupancy.Good F cfg fit κ env then 1 else 0 : ℝ≥0∞) := by
  split
  · exact prEvent_le_one _
  next h =>
    have good := not_not.mp h
    exact (prEvent_eq_zero_of_forall_not _ _ fun z hit =>
      good.not_heavy cover number dev G z hit.2).le

private theorem widen {a : ℕ} (h : a ≤ 256) : a ≤ 384 := by omega

variable (F : Finset ByteArray) (κ : ℕ) (env : Occupancy.Environment F)
local notation "Outside" => FieldCells.extend F (Prod.fst env)
local notation "ShakeAt" => joinedShake G (Prod.snd env)
local notation "Fits" => widen bits
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc Fits
local notation "Cut" => Occupancy.limit Config κ

variable (request : AnnexPresentationRequest)
variable (P : OracleComp RawSHA Presentation)
local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate ShakeAt request P

local notation "Score" => score (profile := profile) base date pm pairing bp2 Fits
variable (ik : K) (nonce : Nonce)

variable (width : request.nonce.size = 32)
local notation "Frames" => deviceFrame base date pm request width
local notation "Messages" => scalarMessage base date pm pairing bp2

local notation "Selector" => selected ClientRun Frames
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

variable (log : List (Fin L → RawIssuerMessage))

local notation "Recovered(" cover "," number "," outside ")" =>
  Returned (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate policy encodeNonce ShakeAt Fits Messages Selector (decode base date pm request)
    ik log nonce cover number outside

/-- The score, centre distribution and expected number of invocations are
unchanged. The final summand vanishes on every good environment. The caller
can instantiate the prover and log as functions of the environment. -/
theorem wire_recovery_env
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ M ∈ log, policy.admits M)
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    ∃ (b : ℕ) (cover : Cover b) (sel : Selection cover Outside Selector),
    ∀ (n : ℕ) (number : Coordinate b ≃ Fin n),
      let E := PublicFour.joint cover number Outside Messages Selector sel ClientRun Score
      let total := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
      ((fun z => (z.1.1,z.1.2.1)) <$> E =ᵈ
        (fun c => (c,run ClientRun (PublicFour.sha cover number Outside c))) <$>
          ($ᵗ (PublicFour.Words n) : ProbComp _)) ∧
      Pr{let z ← E}[Score z.1.2.1 = true ∧ ¬ Recovered(cover,number,Outside) z] ≤
        (((total+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound Cut) / Fintype.card BindingDigest +
        Pr{let z ← E}[ScalarCollision cover number Outside Messages z] +
        Pr{let z ← E}[DeviceAlias cover number Outside Selector z] +
        (if ¬ Occupancy.Good F Config bits κ env then 1 else 0) ∧
      expRuns E ≤ 1 + ((total+4 : ℕ) : ℝ≥0∞) := by
  obtain ⟨b, cover, sel, recover⟩ := wire_recovery (profile := profile) base date pm pairing bp2
    keyGen key sign issuer point nondegenerate policy encodeNonce ShakeAt Fits request P ik nonce
    width log matched sampled checkedMap seedChecks deviceChecks hlog q budget Outside
  refine ⟨b, cover, sel, ?_⟩
  intro n number
  obtain ⟨centre, loss, runs⟩ := recover n number Cut
  refine ⟨centre, loss.trans (add_le_add le_rfl ?_), runs⟩
  exact heavy_le_bad_environment (cfg := Config) G bits κ env cover number Selector Score _

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
