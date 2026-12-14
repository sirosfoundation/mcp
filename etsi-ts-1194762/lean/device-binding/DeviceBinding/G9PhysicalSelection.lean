-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalScore

/-! # Finite device selection for the physical wire reader

The result type includes a table function. Only finitely many results can
occur in one fixed raw program, because every SHA reply has finite type.
The selector agrees on every possible run, including failed parses.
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

variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)

open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open scoped Classical
noncomputable section
variable (request : AnnexPresentationRequest)
variable (P : OracleComp RawSHA Presentation)
local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request P

local notation "Score" => score (profile := profile) base date pm pairing bp2 fits
variable (ik : K) (nonce : Nonce)

section FiniteRuns

variable {A : Type} (C : OracleComp RawSHA A)

/-- No output-alphabet or input-address finiteness assumption. -/
theorem finiteRuns : (Set.range (run C)).Finite := by
  induction C using OracleComp.inductionOn with
  | pure a =>
    apply (Set.finite_singleton a).subset
    rintro _ ⟨H, rfl⟩
    rfl
  | query_bind addr next ih =>
    apply (Set.finite_iUnion ih).subset
    rintro _ ⟨H, rfl⟩
    refine Set.mem_iUnion.mpr ⟨H addr, H, ?_⟩
    simp [run]

/-- Supply a value from the actual image even on unreachable inputs. -/
def representative (a : A) : Set.range (run C) :=
  if h : a ∈ Set.range (run C) then ⟨a, h⟩
  else ⟨run C (fun _ => 0), ⟨(fun _ => 0), rfl⟩⟩

def selected (dev : A → DeviceFrame) (a : A) : DeviceFrame :=
  dev (representative C a).val

theorem selected_run (dev : A → DeviceFrame) (H : PublicSHA) :
    selected C dev (run C H) = dev (run C H) := by
  have reached : run C H ∈ Set.range (run C) := ⟨H, rfl⟩
  simp only [selected, representative, dite_eq_left reached]

theorem selected_finite (dev : A → DeviceFrame) (outside : PublicSHA) :
    ∃ b : ℕ, ∃ cover : Cover b, Nonempty (Selection cover outside (selected C dev)) := by
  let : Fintype (Set.range (run C)) := (finiteRuns C).fintype
  obtain ⟨b, cover, ⟨s⟩⟩ := finiteSelection outside (fun a : Set.range (run C) => dev a.val)
  exact ⟨b, cover, ⟨⟨fun a => s.rootIndex (representative C a), fun a => s.covers (representative C a)⟩⟩⟩

end FiniteRuns

variable (width : request.nonce.size = 32)
local notation "Frames" => deviceFrame base date pm request width
local notation "Messages" => scalarMessage base date pm pairing bp2

/-- Supply both reader and selector for the physical recovery theorem without
assuming finiteness of arbitrary wire objects or a bound on the table domain. -/
theorem selectable_readback
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce) :
    Readback (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
      nondegenerate encodeNonce shake fits Messages (selected ClientRun Frames)
      (decode base date pm request) ClientRun Score ik nonce ∧
    ∀ outside : PublicSHA, ∃ b : ℕ, ∃ cover : Cover b,
      Nonempty (Selection cover outside (selected ClientRun Frames)) := by
  refine ⟨?_, selected_finite ClientRun Frames⟩
  intro H
  dsimp only
  rw [selected_run]
  exact readback (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate encodeNonce shake fits request P ik nonce width matched sampled H

local notation "Selector" => selected ClientRun Frames
local notation "Conf" => (DeviceConfig.mk shake profile limbs base.transfer.reps base.transfer.bc fits)
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

variable (log : List (Fin L → RawIssuerMessage))

local notation "Recovered(" cover "," number "," outside ")" =>
  Returned (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate policy encodeNonce shake fits Messages Selector (decode base date pm request)
    ik log nonce cover number outside

/-- Apply physical recovery to the raw prover with only its own query
budget. The observer, readback and finite device cover are supplied here.
Collision, alias and heavy-root events are retained explicitly. -/
theorem wire_recovery
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ M ∈ log, policy.admits M)
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) (outside : PublicSHA) :
    ∃ (b : ℕ) (cover : Cover b) (sel : Selection cover outside Selector),
    ∀ (n : ℕ) (number : Coordinate b ≃ Fin n) (cut : ℕ),
      let E := PublicFour.joint cover number outside Messages Selector sel ClientRun Score
      let total := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
      ((fun z => (z.1.1,z.1.2.1)) <$> E =ᵈ
        (fun c => (c,run ClientRun (PublicFour.sha cover number outside c))) <$>
          ($ᵗ (PublicFour.Words n) : ProbComp _)) ∧
      Pr{let z ← E}[Score z.1.2.1 = true ∧ ¬ Recovered(cover,number,outside) z] ≤
        (((total+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound cut) / Fintype.card BindingDigest +
        Pr{let z ← E}[ScalarCollision cover number outside Messages z] +
        Pr{let z ← E}[DeviceAlias cover number outside Selector z] +
        Pr{let z ← E}[Score z.1.2.1 = true ∧ Heavy cover number outside Selector Conf cut z] ∧
      expRuns E ≤ 1 + ((total+4 : ℕ) : ℝ≥0∞) := by
  obtain ⟨law, finite⟩ := selectable_readback (profile := profile) base date pm pairing bp2
    keyGen key sign issuer point nondegenerate encodeNonce shake fits request P ik nonce width matched sampled
  obtain ⟨b, cover, ⟨sel⟩⟩ := finite outside
  refine ⟨b, cover, sel, ?_⟩
  intro n number cut
  exact physical_first_accepting_recovery (profile := profile) base date pm pairing bp2 keyGen key sign
    issuer point nondegenerate policy encodeNonce shake fits Messages Selector (decode base date pm request)
    ClientRun Score ik log nonce cover number outside checkedMap seedChecks deviceChecks hlog law sel cut
    (client_cost (profile := profile) base date pm pairing bp2 keyGen key sign issuer point nondegenerate
      shake request P q budget)

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
