-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourOriginalUnforge
import DeviceBinding.G9RawDisclosures
import DeviceBinding.G9Issuance
import DeviceBinding.DateRangePort
import DeviceBinding.PolynomialPseudonymPort

/-! # Registered BBS, date-range, pseudonym and device unforgeability

One configured issuer answers phase 1 against the policy on original raw
messages. The verifier derives the exact signed positions, opens the exact
scalar-plugin relations, reads the nonce in every challenge statement, and
compares the accepted statement with the complete successful-issuance log.
The challenge model is the mixed ideal interface. -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G9

open CanonicalFourSlot Socket Star

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- The projections read by the two registered scalar-plugin verifiers.
    `dateWired` and `pseudonymWired` identify the ordered native point views. -/
structure RuntimeScalarReads {coreCount k : Nat} {Out : Type}
    (date : DateRangePortConfig coreCount) (pseudonym : PolynomialPseudonymPortConfig coreCount k)
    (points : Out → Fin coreCount → BlsG1) (nonce : Out → ByteArray) where
  dateStatement : Out → DateRangePortStatement
  dateProof : Out → Agm.Range.Proof BLSScalar BlsG1
  pseudonymStatement : Out → PolynomialPseudonymPortStatement k
  pseudonymProof : Out → Pseudonym.Proof BLSScalar k
  dateWired : ∀ o, (dateStatement o).commitment = points o date.position
  pseudonymWired : ∀ o, (pseudonymStatement o).commitments = points o ∘ pseudonym.positions
  dateNonce : ∀ o, bytes (dateStatement o).nonce.val = nonce o
  pseudonymNonce : ∀ o, bytes (pseudonymStatement o).nonce.val = nonce o

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable {Out GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n))
variable (width : ∀ o, (original o).1.size ≤ 64)
variable (date : DateRangePortConfig coreCount) (pseudonym : PolynomialPseudonymPortConfig coreCount k)

/-- The original selected BBS points in the order used by all plugin wires. -/
def runtimeCorePoints (o : Out) : Fin coreCount → BlsG1 :=
  (BbsPortStatement.ofNative L coreCount (original o).2.bbs.statement).commitments

variable (reads : RuntimeScalarReads date pseudonym (runtimeCorePoints base original) (fun o => (original o).1))

noncomputable def registeredScalarPorts : Fin 3 → ScalarVerifierPort Out :=
  Fin.cases (runtimeBbsVerifierPort base pairing bp2 original width) (Fin.cases
    (date.verifierPort base.pedersen reads.dateStatement reads.dateProof)
    (fun _ => pseudonym.verifierPort base.pedersen reads.pseudonymStatement reads.pseudonymProof))

local notation "V" => registeredScalarPorts base pairing bp2 original width date pseudonym reads
local notation "D" => runtimeDevicePort base original

noncomputable def registeredPlugins : (i : Fin 2) → ScalarPluginPort ((V) i.succ) base.pedersen := by
  refine Fin.cases ?_ (fun i => ?_)
  · exact date.pluginPort base.pedersen reads.dateStatement reads.dateProof
  · refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    exact pseudonym.pluginPort base.pedersen reads.pseudonymStatement reads.pseudonymProof

/-- The nonce is carried as an original field at each of the four challenge addresses. -/
def registeredSlotNonce : (i : Fin 4) → Stmt (deviceCodec base) V i → Option ByteArray := by
  refine Fin.lastCases ?_ (fun i => ?_)
  · exact deviceNonce base
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact runtimeBbsNonce
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact fun s => some (bytes s.nonce.val)
      · refine Fin.cases ?_ (fun h => Fin.elim0 h) j
        exact fun s => some (bytes s.nonce.val)

variable {profile : Profile} (messageHash : ByteArray → P256Scalar) (ok : Out → Bool)
variable {K : Type}
variable (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)

local notation "C" => runtimeBbsCorePort base pairing bp2 original width keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 original width date pseudonym reads
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT ok
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT ok C P

/-- For an original presentation, binding at all four actual addresses is
    precisely equality with the nonce carried by that presentation. -/
theorem registeredSlotNonce_original (o : Out) (a : Fin 4 → Answer) (i : Fin 4) :
    registeredSlotNonce base pairing bp2 original width date pseudonym reads i ((S).stmt i (o, a)) =
      some (original o).1 := by
  fin_cases i
  · rfl
  · exact congrArg some (reads.dateNonce o)
  · exact congrArg some (reads.pseudonymNonce o)
  · exact portNonce_original base original o

/-- The ordered plugin commitments come from the selected credential of the
    original BBS/EPH read and the registered date and pseudonym positions. -/
theorem registeredSocket_wired : (X).Wired := by
  apply socket_wired
  · exact fun o _ => runtimeBbsCommitments_original base pairing bp2 original width o
  · intro o _ i
    fin_cases i
    · exact date.wired base.pedersen (reads.dateStatement o) (runtimeCorePoints base original o) (reads.dateWired o)
    · exact pseudonym.wired (reads.pseudonymStatement o) (runtimeCorePoints base original o) (reads.pseudonymWired o)

variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

/-- The registered ROM game on the original parsed presentation, with all
    four answers obtained from the shared random-oracle cache. -/
theorem registeredPortsOriginalRomUnforgeability
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pseudonym.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val))
    (A : UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Out (I).PK L)
    (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (fourSlotOriginalRawUnforgeExp (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT ok C P policy encodeNonce
      (registeredSlotNonce base pairing bp2 original width date pseudonym reads)
      (runtimeRawDisclosed base original policy) A) ≤
      fourSlotRawUnforgeBound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
        tomGT tomHT ok C P policy (runtimeRawDisclosed base original policy)
        (decorateOriginalUnforgeAdv (keys (deviceCodec base) V D) A) q₁ (q₂ + 4) := by
  refine fourSlotOriginalRawUnforgeability (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
    tomGT tomHT ok C P policy encodeNonce _ _ injectiveNonce
    (registeredSocket_wired base pairing bp2 original width date pseudonym reads messageHash ok keyGen key sign
      issuer point nondegenerate) ?_ ?_ ?_ A q₁ q₂ ?_ ?_
  · intro z _
    exact runtimeBbsCore_domain base pairing bp2 original width keyGen key sign issuer point nondegenerate z.1
  · intro z _
    exact runtimeBbsCore_disclosed base pairing bp2 original width policy keyGen key sign issuer point
      nondegenerate checkedMap z.1
  · refine g9RegisteredIssLink (deviceCodec base) V D messageHash base.pedersen tomGT tomHT ok C P
      policy.encode policy.admits base.layout.layout.indexes date.position pseudonym.positions
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_ seedChecks ?_
    · intro s xs hLength
      exact hLength
    · intro s xs hLength hValues
      exact ⟨hLength, hValues⟩
    · intro M admitted
      have selected := deviceChecks M admitted
      change IsDeviceEncoding base.transfer.bx
        (List.ofFn fun j => (policy.encode (M (base.layout.layout.indexes (base.layout.layout.position j)))).val)
      simpa only [base.layout.layout.atPosition] using selected
  · intro pk
    exact (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk)
  · intro st n
    exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n)

end DeviceBinding.AcceptedTranscript.G9
