-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicReplayCertificate
import DeviceBinding.G9PublicFourLoss

/-! # The registered certificate on physical first-accepting replays

Use a scored physical program and a deterministic reader of its result.
The readback law records the actual reached addresses and the local accepting
checks. There is no assumption of compatible replays or extractability.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
local notation "MsgHash(" H ")" => (InnerDigestSigning.p256Representative ∘ H)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type}
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Wire(" H ")" => RegisteredWireOutput base date pm H
local notation "Orig(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.original o)
local notation "Wide(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.width o)
local notation "Ports(" H ")" => registeredScalarPorts base pairing bp2 (Orig(H)) (Wide(H)) date pm
  (originalScalarReads base date pm H)
local notation "Dev(" H ")" => runtimeDevicePort base (Orig(H))
local notation "Address(" H ")" => keys (deviceCodec base) (Ports(H)) (Dev(H))

variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)


open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open scoped Classical
noncomputable section
local notation "Words(" H "," G ")" => publicWords (profile := profile) base date pm H pairing bp2 G fits
local notation "Decorate(" H "," G "," o ")" => (o, Words(H,G) o)
local notation "Pass(" H "," G ")" => publicCheckAt (profile := profile) base date pm H pairing bp2 G fits
local notation "Good(" H ")" => realLayoutOriginalAccepted (profile := profile) base date pm H pairing bp2
  MsgHash(H) keyGen key sign issuer point nondegenerate encodeNonce
local notation "Conf" => (DeviceConfig.mk shake profile limbs base.transfer.reps base.transfer.bc fits)

variable {A : Type} (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (decodeRaw : ∀ t : PublicSHA, A → Option (RegisteredWireOutput base date pm t))
  (client : OracleComp RawSHA A) (score : A → Bool)
  (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)

/-- This condition only concerns a single successful execution. It
does not quantify over pairs of executions or the extraction result. -/
def Readback : Prop :=
  ∀ H, let a := run client H
       score a = true → ∃ o : Wire(H), decodeRaw H a = some o ∧ Good(H) ik nonce Decorate(H,shake,o) ∧
        (∀ i, Pass(H,shake) i o) ∧
        (∀ i : Fin 3, Address(H) i.castSucc o = .inl (mixedScalarDST i,msg a i)) ∧
        Address(H) 3 o = .inr (dev a).key

def siblingTable (a : A) (rs : PublicRounds.Siblings 4 BindingDigest A) : Fin 4 → PublicSHA :=
  Fin.snoc (fun i => changeFirst digest i (msg a i) (rs i.castSucc).1)
    (substitute digest (dev a).key (rs 3).1)

local notation "Next(" H "," a "," rs ")" => siblingTable H msg dev a rs
local notation "Proofs(" H "," F "," r ")" => publicReplayProofs (profile := profile) base date pm H
  pairing bp2 fits F (fun _ => shake) r
local notation "ResultAt(" H ")" => ReplayOutcome (profile := profile) base date pm H pairing bp2
  MsgHash(H) keyGen key sign issuer point nondegenerate policy encodeNonce

variable {b n : ℕ} (cover : Cover b) (number : Coordinate b ≃ Fin n) (outside : PublicSHA)
local notation "Table(" z ")" => PublicFour.sha cover number outside z.1.1

def Returned (z : Response n A) : Prop :=
  let H := Table(z)
  let a := z.1.2.1
  ∃ (o : Wire(H)) (rs : PublicRounds.Siblings 4 BindingDigest A), decodeRaw H a = some o ∧ z.1.2.2 = some rs ∧
    ∃ r : (i : Fin 4) → Wire(Next(H,a,rs) i),
      (∀ i, decodeRaw (Next(H,a,rs) i) (rs i).2 = some (r i)) ∧
      ResultAt(H) ik log nonce Decorate(H,shake,o) Proofs(H,Next(H,a,rs),r)

local notation "Decoded" => Readback (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
  nondegenerate encodeNonce shake fits msg dev decodeRaw client score ik nonce
local notation "Recovered" => Returned (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
  nondegenerate policy encodeNonce shake fits msg dev decodeRaw ik log nonce cover number outside

theorem returned_of_partners (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ M ∈ log, policy.admits M)
    (wireLaw : Decoded) (z : Response n A) (accepted : score z.1.2.1 = true)
    (partners : Partners cover number outside msg dev client score Conf z) : Recovered z := by
  let H := Table(z)
  let a := z.1.2.1
  obtain ⟨eq,rs,retained,scalar,device⟩ := partners
  unfold Readback at wireLaw
  have center := wireLaw H
  change a = run client H at eq
  dsimp only at center
  rw [← eq] at center
  obtain ⟨o,doeq,good,_,addressS,addressD⟩ := center accepted
  let F := Next(H,a,rs)
  have scalarF (i : Fin 3) : F i.castSucc = changeFirst H i (msg a i) (rs i.castSucc).1 := by
    exact Fin.snoc_castSucc ..
  have devF : F 3 = substitute H (dev a).key (rs 3).1 := by
    exact Fin.snoc_last ..
  have reached (i : Fin 4) : (rs i).2 = run client (F i) ∧ score (rs i).2 = true := by
    cases i using Fin.lastCases with
    | last =>
      change (rs 3).2 = run client (F 3) ∧ score (rs 3).2 = true
      rw [devF]; exact ⟨device.1,device.2.1⟩
    | cast j =>
      rw [scalarF]; exact ⟨(scalar j).1,(scalar j).2.1⟩
  have child (i : Fin 4) :
      ∃ r : Wire(F i), decodeRaw (F i) (rs i).2 = some r ∧ Pass(F i,shake) i r ∧
        (∀ l : Fin 3, Address(F i) l.castSucc r = .inl (mixedScalarDST l,msg (rs i).2 l)) ∧
        Address(F i) 3 r = .inr (dev (rs i).2).key := by
    have e := wireLaw (F i)
    dsimp only at e
    rw [← (reached i).1] at e
    obtain ⟨r,d,_,pass,sc,dv⟩ := e (reached i).2
    exact ⟨r,d,pass i,sc,dv⟩
  choose r decoded passed sc dv using child
  refine ⟨o,rs,doeq,retained,r,decoded,?_⟩
  apply certificate_or_break_of_public_replays (profile := profile) base date pm H pairing bp2
    keyGen key sign issuer point nondegenerate policy encodeNonce shake fits F (fun _ => shake) r
    checkedMap seedChecks deviceChecks ik log nonce o hlog good passed
  · intro i
    cases i using Fin.lastCases with
    | last =>
      change Address(H) 3 o = Address(F 3) 3 (r 3)
      rw [addressD,dv]
      exact congrArg Sum.inr device.2.2.1.symm
    | cast j => rw [addressS,sc,(scalar j).2.2.1]
  · have keyOriginal : ((Dev(H)).statement o).val = (dev a).key.1 :=
      congrArg Prod.fst (Sum.inr.inj addressD)
    simp only [Function.comp_apply, keyOriginal, devF, substitute_message]
  · constructor
    · intro i
      unfold publicReplayWords publicWords
      rw [addressS,sc]
      change viewAt H i (msg a i) ≠ viewAt (F i.castSucc) i (msg (rs i.castSucc).2 i)
      rw [scalarF]
      exact Ne.symm (scalar i).2.2.2
    · unfold publicReplayWords publicWords
      rw [addressD,dv]
      change Compatible (reply Conf H (dev a).key) (reply Conf (F 3) (dev (rs 3).2).key)
      rw [devF]
      exact device.2.2.2

/-- Conditional physical-table theorem. One outside table, arbitrary
fixed SHAKE and one scored raw program (including verification). The
reader obligation is pointwise. Returned means the original certificate
reader succeeds or a concrete reduction wins on the same extracted tuple.
This does not bound the three exceptional events or the reduction wins. -/
theorem physical_first_accepting_recovery (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hlog : ∀ M ∈ log, policy.admits M)
    (wireLaw : Decoded)
    (sel : Selection cover outside dev) (cut : ℕ) {q : Nat}
    (costP : IsQueryBoundP client (fun _ => True) q) :
    let E := PublicFour.joint cover number outside msg dev sel client score
    ((fun z => (z.1.1,z.1.2.1)) <$> E =ᵈ
      (fun c => (c,run client (PublicFour.sha cover number outside c))) <$>
        ($ᵗ (PublicFour.Words n) : ProbComp _)) ∧
    Pr{let z ← E}[score z.1.2.1 = true ∧ ¬ Recovered z] ≤
      (((q+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound cut) / Fintype.card BindingDigest +
      Pr{let z ← E}[ScalarCollision cover number outside msg z] +
      Pr{let z ← E}[DeviceAlias cover number outside dev z] +
      Pr{let z ← E}[score z.1.2.1 = true ∧ Heavy cover number outside dev Conf cut z] ∧
    expRuns E ≤ 1 + ((q+4 : ℕ) : ℝ≥0∞) := by
  intro E
  have main := four_first_accepting cover number outside msg dev sel client score Conf cut costP
  refine ⟨main.1,?_,main.2.2⟩
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (four_failure_le cover number outside msg dev sel client score Conf cut costP)
  intro z _ h
  exact ⟨h.1,fun hp => h.2 (returned_of_partners (profile := profile) base date pm pairing bp2
    keyGen key sign issuer point nondegenerate policy encodeNonce shake fits msg dev decodeRaw
    client score ik log nonce cover number outside checkedMap seedChecks deviceChecks hlog wireLaw z h.1 hp)⟩

end
end DeviceBinding.AcceptedTranscript.G9
