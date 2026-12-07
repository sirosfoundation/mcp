-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RealLayoutUnforge

/-! # The registered date and pseudonym relations on a successful issuance -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G9

open CanonicalFourSlot Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable {Out GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n))
variable (width : ∀ o, (original o).1.size ≤ 64)
variable (date : DateRangePortConfig coreCount) (pseudonym : PolynomialPseudonymPortConfig coreCount k)
variable (reads : RuntimeScalarReads date pseudonym (runtimeCorePoints base original) (fun o => (original o).1))
variable {profile : Profile} (messageHash : ByteArray → P256Scalar) (ok : Out → Bool)
variable {K : Type}
variable (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (policy : RegisteredIssuerPolicy L)

local notation "V" => registeredScalarPorts base pairing bp2 original width date pseudonym reads
local notation "C" => runtimeBbsCorePort base pairing bp2 original width keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 original width date pseudonym reads
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "X" => socket (profile := profile) (deviceCodec base) V (runtimeDevicePort base original)
  p256_order_annihilates messageHash base.pedersen tomGT tomHT ok C P

/-- The issued date scalar opens the original date commitment and its canonical
    integer representative lies in the registered inclusive interval. -/
theorem sat_registeredDate (M : Fin L → RawIssuerMessage) (o : Out) (a : Fin 4 → Answer)
    (sat : Sat X policy.encode (runtimeRawDisclosed base original policy ∘ Prod.fst) M (o, a)) :
    let value := policy.encode (M (base.layout.layout.indexes date.position))
    date.lo ≤ value.val ∧ value.val ≤ date.hi ∧
      ∃ opening, Opens base.pedersen (reads.dateStatement o).commitment (value, opening) := by
  obtain ⟨ops, witness, hValues, hOpens, hRel⟩ := sat.2 (0 : Fin 3)
  let value := policy.encode (M (base.layout.layout.indexes date.position))
  change ops = [((witness.1 : BLSScalar), witness.2)] ∧ date.lo ≤ witness.1 ∧ witness.1 ≤ date.hi at hRel
  change List.Forall₂ (Opens base.pedersen) [(reads.dateStatement o).commitment] ops at hOpens
  change ops.map (fun x => some x.1) = [((List.ofFn base.layout.layout.indexes)[date.position.val]?).map
    (fun j => policy.encode (M j))] at hValues
  have same : (witness.1 : BLSScalar) = value := by
    rw [hRel.1] at hValues
    simpa [value] using hValues
  have representative : value.val = witness.1 := by
    rw [← same]
    exact date.packed_val hRel.2.2
  rw [hRel.1, same] at hOpens
  exact ⟨representative ▸ hRel.2.1, representative ▸ hRel.2.2,
    witness.2, (List.forall₂_cons.mp hOpens).1⟩

/-- The openings of the original ordered pseudonym commitments use the
    issued coefficient vector and reproduce the original public nym. -/
theorem sat_registeredPseudonym (M : Fin L → RawIssuerMessage) (o : Out) (a : Fin 4 → Answer)
    (sat : Sat X policy.encode (runtimeRawDisclosed base original policy ∘ Prod.fst) M (o, a)) :
    let values := fun i => policy.encode (M (base.layout.layout.indexes (pseudonym.positions i)))
    ∃ opens : Fin k → BLSScalar × BLSScalar,
      (∀ i, (opens i).1 = values i) ∧
      List.Forall₂ (Opens base.pedersen) (List.ofFn (reads.pseudonymStatement o).commitments) (List.ofFn opens) ∧
      (pseudonym.native (reads.pseudonymStatement o)).output values = (reads.pseudonymStatement o).nym := by
  obtain ⟨ops, witness, hValues, hOpens, hRel⟩ := sat.2 (1 : Fin 3)
  change Fin k → BLSScalar × BLSScalar at witness
  let values := fun i => policy.encode (M (base.layout.layout.indexes (pseudonym.positions i)))
  change ops = List.ofFn witness ∧ (pseudonym.native (reads.pseudonymStatement o)).output (fun i => (witness i).1) =
    (reads.pseudonymStatement o).nym at hRel
  change List.Forall₂ (Opens base.pedersen) (List.ofFn (reads.pseudonymStatement o).commitments) ops at hOpens
  change ops.map (fun x => some x.1) =
    (List.ofFn fun i => (pseudonym.positions i).val).map (fun b => ((List.ofFn base.layout.layout.indexes)[b]?).map
      (fun j => policy.encode (M j))) at hValues
  simp only [hRel.1, List.map_ofFn] at hValues
  have same (i : Fin k) : (witness i).1 = values i := by
    have atIndex := congrFun (List.ofFn_injective hValues) i
    simpa [values, Function.comp_def] using atIndex
  rw [hRel.1] at hOpens
  have outputsEqual := congrArg (pseudonym.native (reads.pseudonymStatement o)).output (funext same)
  exact ⟨witness, same, hOpens, outputsEqual.symm.trans hRel.2⟩

variable {Nonce : Type} [SampleableType Nonce]

open Classical in
/-- The polynomial pseudonym port always extracts openings. Its named plugin
    failure term in the real-layout bound is zero. -/
theorem registeredPseudonymBreak_zero
    (A : UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce (Out × (Fin 4 → Answer))
      (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L) (q₂ : Nat) :
    let p : Fin 3 := 1
    let R := rBrk (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂ p
    adv (brkExp X p R) = 0 := by
  classical
  have empty : IsEmpty ((X).meaning (1 : Fin 3)).Brk := by
    change IsEmpty Empty
    infer_instance
  exact (adv_brk (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂ 1).trans
    ((prEvent_congr _ _ _ fun _ => ⟨fun ⟨_, b, _⟩ => empty.false b, False.elim⟩).trans (prEvent_false _))

end DeviceBinding.AcceptedTranscript.G9
