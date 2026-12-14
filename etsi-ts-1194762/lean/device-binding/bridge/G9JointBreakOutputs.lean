-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointDecoder

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot

noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- All candidates are computed before testing any success predicate. -/
structure Candidates (L : ℕ) where
  forge : (Fin L → BLSScalar) × BlsG1 × BLSScalar
  secret : BLSScalar
  generators : List BLSScalar
  collision : RawIssuerMessage × RawIssuerMessage
  dateRel : List BLSScalar
  deviceRel : List TomScalar

def dateCoeffs (v : BLSScalar × BLSScalar) : List BLSScalar := [v.1,v.2]

def tomCoeffs (v : BindingCollision TomScalar) : List TomScalar :=
  [v.first.1 - v.second.1, v.first.2 - v.second.2]

theorem tomCoeffs_win (v : BindingCollision TomScalar)
    (diff : v.first ≠ v.second)
    (same : v.first.1 • tomGT + v.first.2 • tomHT = v.second.1 • tomGT + v.second.2 • tomHT) :
    IsGenRel [tomGT,tomHT] (tomCoeffs v) := by
  refine ⟨rfl,?_,?_⟩
  · by_cases eq : v.first.1 = v.second.1
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),
        sub_ne_zero.mpr (fun h => diff (Prod.ext eq h))⟩
    · exact ⟨_,List.mem_cons_self,sub_ne_zero.mpr eq⟩
  · simp only [tomCoeffs, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
      List.sum_nil, add_zero, sub_smul]
    rw [sub_add_sub_comm, same, sub_self]

theorem dateCoeffs_win (pg : PedGens BlsG1) (v : BLSScalar × BLSScalar) (diff : v.1 ≠ 0)
    (same : v.1 • pg.Y0 + v.2 • pg.Y1 = 0) : IsGenRel [pg.Y0,pg.Y1] (dateCoeffs v) := by
  refine ⟨rfl,⟨_,List.mem_cons_self,diff⟩,?_⟩
  simpa only [dateCoeffs, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
      List.sum_nil, add_zero] using same

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type}
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce


def collectCandidates (log : List (Fin L → RawIssuerMessage)) (r : ExtOut Decorated Siblings) :
    Candidates L where
  forge := forgeOut X r
  secret := keyOut X r
  generators := relOut X r
  collision := collOut policy.encode (Disclosed ∘ Prod.fst) log r
  dateRel := ((brkOut X 0 r).map (fun v => dateCoeffs v.2)).getD []
  deviceRel := ((brkOut X 2 r).map (fun v => tomCoeffs v.2)).getD []

def Candidates.Wins (sg : SigGens BlsG1 L) (pg : PedGens BlsG1)
    (pol : RegisteredIssuerPolicy L) (sk dom : BLSScalar)
    (log : List (Fin L → RawIssuerMessage)) (v : Candidates L) : Prop :=
  (SigEq sg dom sk v.forge.1 v.forge.2.1 v.forge.2.2 ∧
    v.forge.1 ∉ log.map fun M i => pol.encode (M i)) ∨
  v.secret = sk ∨ IsGenRel (allGens sg pg) v.generators ∨
  (v.collision.1 ≠ v.collision.2 ∧ pol.encode v.collision.1 = pol.encode v.collision.2) ∨
  IsGenRel [pg.Y0,pg.Y1] v.dateRel ∨ IsGenRel [tomGT,tomHT] v.deviceRel

local notation "Collect" => collectCandidates (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy

theorem concrete_break (ik : K) (log : List (Fin L → RawIssuerMessage)) (o : Decorated)
    (sib : (i : Fin 4) → Siblings i)
    (bad : ReplayBreak (profile := profile) base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy ik log o sib) :
    Candidates.Wins base.generators base.pedersen policy ((I).sk ik) ((I).dom ((I).pk ik))
      log (Collect log (some (o,sib))) := by
  rcases bad with hf | hk | hr | hc | ⟨p,s,b,found,win⟩
  · exact .inl hf
  · exact .inr (.inl hk)
  · exact .inr (.inr (.inl hr))
  · exact .inr (.inr (.inr (.inl hc)))
  · refine .inr (.inr (.inr (.inr ?_)))
    fin_cases p
    · left
      change IsGenRel _ (((brkOut X 0 (some (o,sib))).map (fun v => dateCoeffs v.2)).getD [])
      erw [found]
      exact dateCoeffs_win _ b win.1 win.2
    · exact Empty.elim b
    · right
      change IsGenRel _ (((brkOut X 2 (some (o,sib))).map (fun v => tomCoeffs v.2)).getD [])
      erw [found]
      exact tomCoeffs_win b win.1 win.2

/-- The issuer events refer to the scalar at the original domain and the
original successful log. They remain events until a signing-oracle
simulation is established. The other four terms are ordinary Socket games. -/
def candidateLoss {Y : Type} (P0 : ProbComp Y)
    (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (sk : BLSScalar) (dom : Y → BLSScalar) (log : Y → List (Fin L → RawIssuerMessage))
    (out : Y → Candidates L) : ℝ≥0∞ :=
  Pr{let z ← P0}[let f := (out z).forge;
                  SigEq sg (dom z) sk f.1 f.2.1 f.2.2 ∧
                    f.1 ∉ (log z).map fun M i => pol.encode (M i)] +
  (Pr{let z ← P0}[(out z).secret = sk] +
  (adv (relExp (allGens sg pg) ((fun z => (out z).generators) <$> P0)) +
  (adv (collExp pol.encode ((fun z => (out z).collision) <$> P0)) +
  (adv (relExp [pg.Y0,pg.Y1] ((fun z => (out z).dateRel) <$> P0)) +
   adv (relExp [tomGT,tomHT] ((fun z => (out z).deviceRel) <$> P0))))))

theorem candidateLoss_le_sum {Y : Type} (P0 : ProbComp Y)
    (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (sk : BLSScalar) (dom : Y → BLSScalar) (log : Y → List (Fin L → RawIssuerMessage))
    (out : Y → Candidates L) :
    Pr{let z ← P0}[Candidates.Wins sg pg pol sk (dom z) (log z) (out z)] ≤
      candidateLoss P0 sg pg pol sk dom log out := by
  let forg := fun z => let f := (out z).forge
                       SigEq sg (dom z) sk f.1 f.2.1 f.2.2 ∧
                         f.1 ∉ (log z).map fun M i => pol.encode (M i)
  let kr := fun z => (out z).secret = sk
  let rel := fun z => IsGenRel (allGens sg pg) (out z).generators
  let col := fun z => (out z).collision.1 ≠ (out z).collision.2 ∧
    pol.encode (out z).collision.1 = pol.encode (out z).collision.2
  let rg := fun z => IsGenRel [pg.Y0,pg.Y1] (out z).dateRel
  let dv := fun z => IsGenRel [tomGT,tomHT] (out z).deviceRel
  have hr : adv (relExp (allGens sg pg) ((fun z => (out z).generators) <$> P0)) =
      Pr{let z ← P0}[rel z] := by simp [adv,relExp,rel]
  have hc : adv (collExp pol.encode ((fun z => (out z).collision) <$> P0)) =
      Pr{let z ← P0}[col z] := by simp [adv,collExp,col]
  have hg : adv (relExp [pg.Y0,pg.Y1] ((fun z => (out z).dateRel) <$> P0)) =
      Pr{let z ← P0}[rg z] := by simp [adv,relExp,rg]
  have hd : adv (relExp [tomGT,tomHT] ((fun z => (out z).deviceRel) <$> P0)) =
      Pr{let z ← P0}[dv z] := by simp [adv,relExp,dv]
  unfold candidateLoss
  rw [hr,hc,hg,hd]
  exact (prEvent_or_le P0 forg (fun z => kr z ∨ rel z ∨ col z ∨ rg z ∨ dv z)).trans
    (add_le_add le_rfl ((prEvent_or_le P0 kr (fun z => rel z ∨ col z ∨ rg z ∨ dv z)).trans
      (add_le_add le_rfl ((prEvent_or_le P0 rel (fun z => col z ∨ rg z ∨ dv z)).trans
        (add_le_add le_rfl ((prEvent_or_le P0 col (fun z => rg z ∨ dv z)).trans
          (add_le_add le_rfl (prEvent_or_le P0 rg dv))))))))

theorem candidate_bound {Y : Type} (P0 : ProbComp Y)
    (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (sk : BLSScalar) (dom : Y → BLSScalar) (log : Y → List (Fin L → RawIssuerMessage))
    (out : Y → Candidates L) (ok returned valid : Y → Prop) (loss : ℝ≥0∞)
    (recovery : Pr{let z ← P0}[ok z ∧ ¬ returned z] ≤ loss)
    (split : ∀ z, returned z → valid z ∨ Candidates.Wins sg pg pol sk (dom z) (log z) (out z)) :
    Pr{let z ← P0}[ok z ∧ ¬ valid z] ≤ loss + candidateLoss P0 sg pg pol sk dom log out := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le P0 (fun z => ok z ∧ ¬ returned z)
      (fun z => Candidates.Wins sg pg pol sk (dom z) (log z) (out z))).trans
      (add_le_add recovery (candidateLoss_le_sum P0 sg pg pol sk dom log out)))
  intro z _ fail
  by_cases r : returned z
  · exact .inr ((split z r).resolve_left fail.2)
  · exact .inl ⟨fail.1,r⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
