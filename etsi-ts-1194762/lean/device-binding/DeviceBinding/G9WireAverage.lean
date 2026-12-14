-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireOccupancy
import DeviceBinding.G9HeavyAverage

/-! Average physical recovery over the two early tables while keeping the
original wire result, the raw client and its residual events. -/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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


variable (F : Finset ByteArray)
local notation "Env" => Occupancy.Environment F
local notation "Outside(" e ")" => FieldCells.extend F (Prod.fst e)
local notation "ShakeAt(" e ")" => joinedShake G (Prod.snd e)
private theorem weakenBits {a : ℕ} (h : a ≤ 256) : a ≤ 384 := by omega
local notation "Fits" => weakenBits bits
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc Fits
local notation "Cut" => Occupancy.limit Config 528

variable (request : AnnexPresentationRequest)
variable (P : Occupancy.Environment F → OracleComp RawSHA Presentation)
local notation "ClientRun(" e ")" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate ShakeAt(e) request (P e)
local notation "Score" => score (profile := profile) base date pm pairing bp2 Fits
variable (ik : K) (nonce : Nonce)
variable (width : request.nonce.size = 32)
local notation "Frames" => deviceFrame base date pm request width
local notation "Messages" => scalarMessage base date pm pairing bp2
local notation "Selector(" e ")" => selected ClientRun(e) Frames
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

variable (log : Occupancy.Environment F → List (Fin L → RawIssuerMessage))
local notation "Recovered(" e "," cover "," number ")" =>
  Returned (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate policy encodeNonce ShakeAt(e) Fits Messages Selector(e) (decode base date pm request)
    ik (log e) nonce cover number Outside(e)

/-- The retained output has its original marginal for each environment.
The joint probability uses both early tables, original and replay searches.
The log must be admissible. This statement does not generate an issuance log,
identify a signing history, or cost the reductions in the returned event. -/
theorem wire_recovery_averaged
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ e, ∀ M ∈ log e, policy.admits M)
    (q : Nat) (budget : ∀ e, IsQueryBoundP (P e) (fun _ => True) q)
    (size : limbs * base.transfer.reps ≤ 65536)
    (entropy : 128 ≤ base.transfer.bc * base.transfer.reps)
    (covers : Occupancy.deviceKeys Config ⊆ F) :
    ∃ (b : Env → ℕ) (cover : ∀ e, Cover (b e))
      (sel : ∀ e, Selection (cover e) Outside(e) Selector(e)),
    ∀ (n : Env → ℕ) (number : ∀ e, Coordinate (b e) ≃ Fin (n e)),
      let E := fun e => PublicFour.joint (cover e) (number e) Outside(e)
        Messages Selector(e) (sel e) ClientRun(e) Score
      let J := Occupancy.after (X := fun e => Response (n e) (Result base date pm)) E
      let total := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
      (∀ e, ((fun z => (z.1.1,z.1.2.1)) <$> E e =ᵈ
        (fun c => (c,run ClientRun(e) (PublicFour.sha (cover e) (number e) Outside(e) c))) <$>
          ($ᵗ (PublicFour.Words (n e)) : ProbComp _))) ∧
      Pr{let z ← J}[Score z.2.1.2.1 = true ∧ ¬ Recovered(z.1,cover z.1,number z.1) z.2] ≤
        (((total+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound Cut) / Fintype.card BindingDigest +
        Pr{let z ← J}[ScalarCollision (cover z.1) (number z.1) Outside(z.1) Messages z.2] +
        Pr{let z ← J}[DeviceAlias (cover z.1) (number z.1) Outside(z.1) Selector(z.1) z.2] +
        1 / 2^256 ∧
      (∀ e, expRuns (E e) ≤ 1 + ((total+4 : ℕ) : ℝ≥0∞)) := by
  have one := fun e => wire_recovery_env (profile := profile) base date pm pairing bp2
    keyGen key sign issuer point nondegenerate policy encodeNonce G bits F 528 e request (P e)
    ik nonce width (log e) matched sampled checkedMap seedChecks deviceChecks (hlog e) q (budget e)
  choose b cover sel ht using one
  refine ⟨b, cover, sel, ?_⟩
  intro n number E J total
  have result := fun e => ht e (n e) (number e)
  refine ⟨fun e => (result e).1, ?_, fun e => (result e).2.2⟩
  refine le_trans ?_ (add_le_add le_rfl (Occupancy.good_528 Config bits size entropy F covers))
  refine Occupancy.average_good (X := fun e => Response (n e) (Result base date pm))
    E (Occupancy.Good F Config bits 528) _ _ _ _ ?_
  intro e good
  have u := (result e).2.1
  simp only [good, not_true_eq_false, ite_false, add_zero] at u
  exact u

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
