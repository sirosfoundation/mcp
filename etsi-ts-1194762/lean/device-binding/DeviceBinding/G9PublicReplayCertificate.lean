-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ReplayCertificate
import DeviceBinding.InnerDigestNativeChecks
import DeviceBinding.SharedShaReplayNative

/-! # Deterministic G9 recovery on four public replay tables

Each replay is an actual registered wire output read with its own SHA
function. A single slot must pass on its own SHA/XMD and SHAKE responses.
All use the same verifier configuration. Only the device replay needs to
retain the P-256 representative of the signed message.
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
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
local notation "MsgHash(" H ")" => (InnerDigestSigning.p256Representative ∘ H)
local notation "messageHash" => MsgHash(digest)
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

local notation "Wire(" H ")" => RegisteredWireOutput base date pm H
local notation "Orig(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.original o)
local notation "Wide(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.width o)
local notation "Ports(" H ")" => registeredScalarPorts base pairing bp2 (Orig(H)) (Wide(H)) date pm
  (originalScalarReads base date pm H)
local notation "Dev(" H ")" => runtimeDevicePort base (Orig(H))
local notation "Scene(" H ")" => setting (profile := profile) (deviceCodec base) (Ports(H)) (Dev(H))
  p256_order_annihilates MsgHash(H) base.pedersen tomGT tomHT (fun _ => true)
local notation "Address(" H ")" => keys (deviceCodec base) (Ports(H)) (Dev(H))
local notation "Outcome" => ReplayOutcome (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy encodeNonce

variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)

/-- At each public address only the selected half of the padded word is queried. -/
noncomputable def publicWord (addr : Key) : Answer :=
  match addr with
  | .inl (dst, text) => (toFieldWord (fixedExpand digest text dst), (default : Answer).2)
  | .inr dev => ((default : Answer).1,
      fixedDeviceAnswer digest shake profile limbs base.transfer.reps base.transfer.bc fits dev)

/-- The native reader sees exactly the registered scalar residue or device response. -/
def publicReply (addr : Key) : Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
  match addr with
  | .inl (dst, text) => .inl (bbsScalarView (toFieldWord (fixedExpand digest text dst)))
  | .inr dev => .inr (fixedDeviceAnswer digest shake profile limbs base.transfer.reps base.transfer.bc fits dev)

theorem mixedReply_publicWord (addr : Key) :
    mixedReply addr (publicWord (profile := profile) base digest shake fits addr) =
    publicReply (profile := profile) base digest shake fits addr := by
  rcases addr with ⟨_, _⟩ | _
  · rfl
  · rfl

/-- Invoke the existing XMD or the coherent device callback on the retained key. -/
def readPublicReply (addr : Key) :
    OracleComp SharedShaReplay.Client (Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc) :=
  match addr with
  | .inl addr => Sum.inl <$> SharedShaReplay.scalar addr
  | .inr dev => Sum.inr <$> readDeviceAnswer profile limbs base.transfer.reps base.transfer.bc fits dev

theorem readPublicReply_fixed (addr : Key) :
    fixedClient digest shake (readPublicReply (profile := profile) base fits addr) =
      pure (publicReply base digest shake fits addr) := by
  rcases addr with ⟨dst, text⟩ | dev
  · simp only [fixedClient, readPublicReply, simulateQ_map, SharedShaReplay.scalar, simulateQ_spec_query,
      fixedClientImpl, map_pure, publicReply]
  · have device := readDeviceAnswer_fixed digest shake profile limbs base.transfer.reps base.transfer.bc fits dev
    simp only [fixedClient] at device
    simp only [fixedClient, readPublicReply, simulateQ_map, device, map_pure, publicReply]

/-- All four decorations come from one public SHA/SHAKE assignment. -/
noncomputable def publicWords (o : Output) (i : Fin 4) : Answer :=
  publicWord base digest shake fits (Address(digest) i o)

local notation "Words(" H "," G ")" => publicWords (profile := profile) base date pm H pairing bp2 G fits
local notation "Decorate(" H "," G "," o ")" => (o, Words(H,G) o)

/-- This native check reads a single verifier position. -/
def publicCheckAt (i : Fin 4) (o : Output) : Prop :=
  nativeCheckAt (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
    base.pedersen tomGT tomHT i o (publicReply base digest shake fits (Address(digest) i o)) = true

local notation "Pass(" H "," G ")" => publicCheckAt (profile := profile) base date pm H pairing bp2 G fits

theorem publicCheckAt_accepts (i : Fin 4) (o : Output) (pass : Pass(digest,shake) i o) :
    ((S).fs i).accepts ((S).stmt i Decorate(digest,shake,o)) ((S).proof i Decorate(digest,shake,o))
      (Words(digest,shake) o i) = true := by
  rw [setting_accepts_at]
  unfold publicWords
  rw [mixedReply_publicWord]
  exact pass

variable (H : ByteArray → BindingDigest) (G : ByteArray → Prefix128)

/-- The statement of the selected slot is unchanged by retyping it for the original table. -/
noncomputable def replayStatementAt (i : Fin 4) (r : Wire(H)) :
    Stmt (deviceCodec base) V i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ((Ports(H)) 0).statement r
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact ((Ports(H)) 1).statement r
    · refine Fin.cases ?_ (fun m => ?_) l
      · exact ((Ports(H)) 2).statement r
      · refine Fin.cases ?_ (fun n => Fin.elim0 n) m
        exact (Dev(H)).statement r

/-- Keep the actual local proof and its own public challenge for each sibling. -/
noncomputable def replayProofAt (i : Fin 4) (r : Wire(H)) : Siblings i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Scene(H)).proof 0 Decorate(H,G,r)
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact (Scene(H)).proof 1 Decorate(H,G,r)
    · refine Fin.cases ?_ (fun m => ?_) l
      · exact (Scene(H)).proof 2 Decorate(H,G,r)
      · refine Fin.cases ?_ (fun n => Fin.elim0 n) m
        exact (Scene(H)).proof 3 Decorate(H,G,r)

local notation "ReStmt(" H ")" => replayStatementAt base date pm digest pairing bp2 H
local notation "ReProof(" H "," G ")" => replayProofAt (profile := profile) base date pm digest
  pairing bp2 fits H G

theorem replay_address (i : Fin 4) (r : Wire(H)) :
    (S).hashIn i (ReStmt(H) i r) (((S).fs i).firstMsg (ReStmt(H) i r) (ReProof(H,G) i r)) =
      Address(H) i r := by
  fin_cases i <;> rfl

theorem replay_accepts (i : Fin 4) (r : Wire(H)) (pass : Pass(H,G) i r)
    (retain : i = 3 → MsgHash(H) ((Dev(H)).statement r).val = messageHash ((Dev(H)).statement r).val) :
    ((S).fs i).accepts (ReStmt(H) i r) (ReProof(H,G) i r) (Words(H,G) r i) = true := by
  have check := publicCheckAt_accepts base date pm H pairing bp2 G fits i r pass
  fin_cases i
  · exact check
  · exact check
  · exact check
  · have hc := nativeDeviceFS_checks_congr_hash p256_order_annihilates base.pedersen tomGT tomHT
      messageHash MsgHash(H)
      ((deviceCodec base).nativeStatement ((Dev(H)).statement r) base.transfer.bx)
      ((deviceCodec base).toMixed ((Dev(H)).statement r)
        ⟨(Dev(H)).first r, (Dev(H)).response r, Words(H,G) r 3⟩).1 (retain rfl).symm
    exact (congrArg (fun b => b && decide (Words(H,G) r 3 = Words(H,G) r 3)) hc).trans check

/-- The actual scalar residues must differ. The EPH slot requires compatibility
of the derived words, including all transfer, link and SM challenges. -/
def ReplayCompatible (a b : Fin 4 → Answer) : Prop :=
  (∀ i : Fin 3, bbsScalarView (a i.castSucc).1 ≠ bbsScalarView (b i.castSucc).1) ∧
  Compatible (a 3).2.2 (b 3).2.2

theorem replayCompatible_slots (a b : Fin 4 → Answer) (compat : ReplayCompatible base a b)
    (i : Fin 4) :
    (fourSlot profile limbs base.transfer.reps base.transfer.bc i).compat (a i) (b i) = true := by
  fin_cases i
  · exact decide_eq_true (compat.1 0)
  · exact decide_eq_true (compat.1 1)
  · exact decide_eq_true (compat.1 2)
  · exact (deviceDerivedSlot_compat_iff _ _).mpr compat.2

variable (shaAt : Fin 4 → ByteArray → BindingDigest) (shakeAt : Fin 4 → ByteArray → Prefix128)
variable (r : (i : Fin 4) → RegisteredWireOutput base date pm (shaAt i))

noncomputable def publicReplayProofs (i : Fin 4) : Siblings i :=
  ReProof(shaAt i,shakeAt i) i (r i)

noncomputable def publicReplayWords (i : Fin 4) : Answer :=
  Words(shaAt i,shakeAt i) (r i) i

local notation "ReplayProofs" => publicReplayProofs (profile := profile) base date pm digest pairing bp2
  fits shaAt shakeAt r
local notation "ReplayWords" => publicReplayWords (profile := profile) base date pm pairing bp2
  fits shaAt shakeAt r

/-- Only the device replay needs to preserve an interpreted table value. Key
equality transports its original signed message to the sibling. The binding
digest and all challenge words may be recomputed. -/
theorem certificate_or_break_of_public_replays
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)
    (o : Output) (hlog : ∀ M ∈ log, policy.admits M)
    (good : Accepted ik nonce Decorate(digest,shake,o))
    (pass : ∀ i, Pass(shaAt i,shakeAt i) i (r i))
    (same : ∀ i, Address(digest) i o = Address(shaAt i) i (r i))
    (retain : MsgHash(shaAt 3) ((D).statement o).val = messageHash ((D).statement o).val)
    (compatible : ReplayCompatible base (Words(digest,shake) o) ReplayWords) :
    Outcome ik log nonce Decorate(digest,shake,o) ReplayProofs := by
  refine certificate_or_break_of_local_replays base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce checkedMap seedChecks deviceChecks
    ik log nonce Decorate(digest,shake,o) ReplayProofs hlog good
    (fun i => ReStmt(shaAt i) i (r i)) ReplayWords ?_ ?_ (replayCompatible_slots base _ _ compatible)
  · intro i
    refine replay_accepts base date pm digest pairing bp2 fits (shaAt i) (shakeAt i) i (r i) (pass i) ?_
    rintro rfl
    have message := ((deviceCodec base).mixedHashIn_inj
      (s := (D).statement o) (s' := (Dev(shaAt 3)).statement (r 3))
      (c := (D).first o) (c' := (Dev(shaAt 3)).first (r 3)) (same 3)).1
    rw [← message]
    exact retain
  · intro i
    exact (same i).trans (replay_address base date pm digest pairing bp2 fits
      (shaAt i) (shakeAt i) i (r i)).symm


end DeviceBinding.AcceptedTranscript.G9
