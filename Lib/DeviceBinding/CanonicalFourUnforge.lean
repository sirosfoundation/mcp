-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourSocket
import DeviceBinding.AcceptedTranscript
import DeviceBinding.CanonicalLiveAuthentication
import Socket.Proofs.Unforge.Theorem

/-! # ROM unforgeability before the request nonce

The four verifier roles are BBS, date-range, pseudonym and device-binding.
The issuer signs the scalar encoding of the accepted vector. The experiment
records the original message vector only when the signer returns a signature.
The win test compares raw disclosures and the three plugin relations against
each successful issuance. Reduction advantages are those of the socket games.
-/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.CanonicalFourSlot

open Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- The issued message representation keeps the bytes and their registered type.
    `scalar` contains the canonical 32-octet spelling of a field element. -/
inductive RawIssuerMessage where
  | octets (word : ByteArray)
  | scalar (word : ByteArray)
  deriving DecidableEq, Inhabited

inductive RawIssuerMessage.Kind where
  | octets
  | scalar
  deriving DecidableEq

def RawIssuerMessage.fits : RawIssuerMessage.Kind → RawIssuerMessage → Prop
  | .octets, .octets _ => True
  | .scalar, .scalar word => word.size = 32 ∧ AcceptedTranscript.unsigned (AcceptedTranscript.octets word) < bbsScalarOrder
  | _, _ => False

/-- The fixed OCTETS map and the scalar-word decoder share the issuer's scalar
    input. A malformed scalar word is rejected before this decoder is used. -/
def RawIssuerMessage.encode (octetsToScalar : ByteArray → BLSScalar) : RawIssuerMessage → BLSScalar
  | .octets word => octetsToScalar word
  | .scalar word => AcceptedTranscript.unsigned (AcceptedTranscript.octets word)

structure RegisteredIssuerPolicy (L : Nat) where
  kind : Fin L → RawIssuerMessage.Kind
  octetsToScalar : ByteArray → BLSScalar
  attributes : (Fin L → RawIssuerMessage) → Prop

def RegisteredIssuerPolicy.encode {L : Nat} (policy : RegisteredIssuerPolicy L) : RawIssuerMessage → BLSScalar :=
  RawIssuerMessage.encode policy.octetsToScalar

/-- The registered attribute handlers run before the signing operation. -/
def RegisteredIssuerPolicy.admits {L : Nat} (policy : RegisteredIssuerPolicy L)
    (vector : Fin L → RawIssuerMessage) : Prop :=
  (∀ i, (vector i).fits (policy.kind i)) ∧ policy.attributes vector

noncomputable def RegisteredIssuerPolicy.issue {G : Type} {L : Nat} (policy : RegisteredIssuerPolicy L)
    (I : Issuer BLSScalar G L) (key : I.K) (vector : Fin L → RawIssuerMessage) : Option (G × BLSScalar) :=
  gameIssue policy.encode policy.admits key vector (I := I)

theorem RegisteredIssuerPolicy.issue_some {G : Type} {L : Nat} (policy : RegisteredIssuerPolicy L)
    (I : Issuer BLSScalar G L) (key : I.K) (vector : Fin L → RawIssuerMessage) (sig : G × BLSScalar) :
    policy.issue I key vector = some sig ↔
      policy.admits vector ∧ I.sign key (fun i => policy.encode (vector i)) = some sig := by
  classical
  by_cases admitted : policy.admits vector <;> simp [RegisteredIssuerPolicy.issue, gameIssue, admitted]

/-- A fixed output statement reads at most one encoded nonce per role. -/
def directNonce {Stmt : Fin 4 → Type} {Nonce : Type} (encodeNonce : Nonce → ByteArray)
    (slotNonce : (i : Fin 4) → Stmt i → Option ByteArray) (i : Fin 4) (s : Stmt i) (n : Nonce) : Prop :=
  slotNonce i s = some (encodeNonce n)

theorem directNonce_bound {Stmt : Fin 4 → Type} {Nonce : Type} [Fintype Nonce]
    (encodeNonce : Nonce → ByteArray) (injective : Function.Injective encodeNonce)
    (slotNonce : (i : Fin 4) → Stmt i → Option ByteArray) :
    NonceBound (directNonce encodeNonce slotNonce) (fun _ => 1) := by
  classical
  intro i s
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha := (Finset.mem_filter.mp ha).2
  have hb := (Finset.mem_filter.mp hb).2
  exact injective (Option.some.inj (ha.symm.trans hb))

/-- Lookup of the original signed position, retaining the registered wire order. -/
theorem wire_issuedValues {F : Type} {L coreCount count : Nat} (indexes : Fin coreCount → Fin L)
    (positions : Fin count → Fin coreCount) (value : Fin L → F) :
    (List.ofFn fun i => (positions i).val).filterMap
        (fun b => ((List.ofFn indexes)[b]?).map value) =
      List.ofFn (fun i => value (indexes (positions i))) := by
  have look (i : Fin count) : ((List.ofFn indexes)[(positions i).val]?).map value =
      some (value (indexes (positions i))) := by simp [(positions i).isLt]
  have mapOfFn {Y : Type} (f : Fin count → Y) :
      (List.ofFn fun i : Fin count => i).map f = List.ofFn f := by
    rw [List.map_ofFn]
    rfl
  rw [← mapOfFn (fun i => (positions i).val), ← mapOfFn (fun i => value (indexes (positions i))),
    List.filterMap_map, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro i _
  exact look i

section Game

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) codec scalar device order messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins

/-- The registered challenge DSTs and the statically tagged device address give one slot per key. -/
theorem unforge_hashMult : HashMult S 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o, hi⟩ j ⟨o', hj⟩
  apply mixedAddress_identifies_slot i j (rolePayload scalar i o.1) (rolePayload scalar j o'.1)
  rw [← keys_role codec scalar device, ← keys_role codec scalar device,
    ← setting_hashOf codec scalar device order messageHash pg GT HT ok,
    ← setting_hashOf codec scalar device order messageHash pg GT HT ok, hi, hj]

variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)
variable (slotNonce : (i : Fin 4) → Stmt codec scalar i → Option ByteArray)
variable (disclosed : Out → List (Fin L × RawIssuerMessage))


open Classical in
/-- Pre-nonce issuance, post-nonce verification, and exact policy freshness on the
    concrete socket. The output's cached answers are only decoration. -/
noncomputable def fourSlotRawUnforgeExp
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Output I.PK L) : ProbComp Bool :=
  unforgeExp (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits (directNonce encodeNonce slotNonce) (disclosed ∘ Prod.fst) A

open Classical in
/-- The named reduction cost of this exact experiment. Date-range and the
    polynomial pseudonym can discharge their own break terms through their ports. -/
noncomputable def fourSlotRawUnforgeBound
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Output I.PK L) (q₁ q₂ : Nat) : ℝ≥0∞ :=
  (q₁ * 4 : ℝ≥0∞) / Fintype.card Nonce +
  ((q₂ + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
  adv (forgeExp I (X).sg (rForge (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂)) +
  adv (keyExp I (rKey (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂)) +
  adv (relExp (allGens (X).sg (X).pg) (rRel (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂)) +
  adv (collExp policy.encode (rColl (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits (disclosed ∘ Prod.fst) A q₂)) +
  ∑ p, adv (brkExp X p (rBrk (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits A q₂ p))

/-- The four-slot reduction with the recorded byte vectors, direct nonce paths,
    fixed challenge multiplicity and the proved mixed-answer extraction loss. -/
theorem fourSlotRawUnforgeability
    (injectiveNonce : Function.Injective encodeNonce)
    (hWired : (X).Wired) (hDomain : DomOK X)
    (hDisclosed : DisclosedOK X policy.encode (disclosed ∘ Prod.fst))
    (hIssued : IssLink X policy.encode policy.admits)
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Output I.PK L) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (fourSlotRawUnforgeExp codec scalar device order messageHash pg GT HT ok core plugins policy
      encodeNonce slotNonce disclosed A) ≤
      fourSlotRawUnforgeBound codec scalar device order messageHash pg GT HT ok core plugins policy disclosed A q₁ q₂ := by
  classical
  have bound := Socket.unforge (Chal := Answer) (Nonce := Nonce) X policy.encode policy.admits (directNonce encodeNonce slotNonce)
    (fun _ => 1) (disclosed ∘ Prod.fst) 1 (fourEll profile limbs cfg.reps cfg.bc)
    (unforge_hashMult codec scalar device order messageHash pg GT HT ok)
    (fourSlotBounds profile limbs cfg.reps cfg.bc)
    (socket_coreSound codec scalar device order messageHash pg GT HT ok core plugins)
    (socket_plugSound codec scalar device order messageHash pg GT HT ok core plugins)
    hWired hDisclosed hDomain hIssued (directNonce_bound encodeNonce injectiveNonce slotNonce) A q₁ q₂
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  simpa only [fourSlotRawUnforgeExp, fourSlotRawUnforgeBound, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul, mul_one,
    show (3 + 1 : Nat) = 4 from rfl, Nat.cast_ofNat, show (3 + 1 : ℝ≥0∞) = 4 by norm_num] using bound

end Game

end DeviceBinding.CanonicalFourSlot
