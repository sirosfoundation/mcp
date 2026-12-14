-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireRegistration
import DeviceBinding.G9AttemptMarginal

/-! One fixed-setup statement including marginal, probability, and run count. -/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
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

variable (G : ByteArray → Prefix128) (valid : base.transfer.Valid)

open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork
open scoped Classical
noncomputable section


local notation "Outside(" F "," e ")" => FieldCells.extend F (Prod.fst e)
local notation "ShakeAt(" e ")" => joinedShake G e
local notation "Bits" => And.left (transfer_conditions base valid)
local notation "Fits" => Nat.le_trans Bits (by decide : 256 ≤ 384)
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc Fits

variable (request : AnnexPresentationRequest)
variable (P : DigestWords → OracleComp RawSHA Presentation)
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

variable (log : DigestWords → List (Fin L → RawIssuerMessage))
local notation "Clients" => (fun u : DigestWords => ClientRun(u))
local notation "Devices" => (fun u : DigestWords => Selector(u))
local notation "Recovered(" F "," e "," cover "," number ")" =>
  Returned (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate policy encodeNonce ShakeAt(e.2) Fits Messages Selector(e.2) (decode base date pm request)
    ik (log e.2) nonce cover number Outside(F,e)

/-- Fix one cover over all clients and outside tables. The raw prover
can use the SHAKE prefix history, but accesses SHA only through its query port.
The joint probability uses both early tables, original and replay searches.
The log must be admissible. This statement does not generate an issuance log,
identify a signing history, or cost the reductions in the returned event. -/
theorem registered_wire_recovery
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ e, ∀ M ∈ log e, policy.admits M)
    (q : Nat) (budget : ∀ e, IsQueryBoundP (P e) (fun _ => True) q)
    (scalarCut aliasCut : ℕ) :
    ∃ (b : ℕ) (C : Cover b) (n : ℕ) (number : Coordinate b ≃ Fin n)
      (sel : ∀ u H, Selection C H Selector(u)),
    ∀ F : Finset ByteArray, Occupancy.fullKeys C number Messages Devices Clients Config ⊆ F →
      let E := Occupancy.attempt C number Messages Devices Clients sel Score F
      let J := Occupancy.after (X := fun _ => Response n (Result base date pm)) E
      let total := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
      ((fun z => (z.1.2,z.2.1.2.1)) <$> J =ᵈ
        (do let u ← $ᵗ DigestWords
            let a ← runPublic (publicBbsReader ClientRun(u)) (fun _ => none)
            pure (u,a.1))) ∧
      Pr{let z ← J}[Score z.2.1.2.1 = true ∧ ¬ Recovered(F,z.1,C,number) z.2] ≤
        Occupancy.physicalLoss Config total scalarCut aliasCut ∧
      (∀ e, expRuns (E e) ≤ 1 + ((total+4 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨b, C, n, number, sel, recover⟩ :=
    wire_recovery_priced (profile := profile) base date pm pairing bp2 keyGen key sign issuer
      point nondegenerate policy encodeNonce G Bits request P ik nonce width log matched sampled
      checkedMap seedChecks deviceChecks hlog q budget (transfer_conditions base valid).2.1
      (transfer_conditions base valid).2.2 scalarCut aliasCut
  refine ⟨b,C,n,number,sel,?_⟩
  intro F covers
  exact ⟨Occupancy.attempt_marginal C number Messages Devices Clients sel Score F Config covers,
    (recover F (Finset.Subset.trans Finset.subset_union_left covers)).2⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
