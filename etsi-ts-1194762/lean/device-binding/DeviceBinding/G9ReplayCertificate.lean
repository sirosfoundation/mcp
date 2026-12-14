-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingRecovery

/-! # Deterministic recovery from four local replays at the original addresses

The original carries the successful issuer log, nonce and decoration. A replay
only supplies the proof for its own slot. Equal retained keys recover the same
statement and first message by injectivity of the registered readers.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot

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

/-- All five alternatives use the original extractor outputs and successful issuer log. -/
def ReplayBreak (ik : K) (log : List (Fin L → RawIssuerMessage)) (o : Decorated)
    (sib : (i : Fin 4) → Siblings i) : Prop :=
  let r : ExtOut Decorated Siblings := some (o, sib)
  let collision := collOut policy.encode (Disclosed ∘ Prod.fst) log r
  (SigEq (X).sg ((I).dom ((I).pk ik)) ((I).sk ik) (forgeOut X r).1 (forgeOut X r).2.1
      (forgeOut X r).2.2 ∧ (forgeOut X r).1 ∉ log.map fun M i => policy.encode (M i)) ∨
    keyOut X r = (I).sk ik ∨ IsGenRel (allGens (X).sg (X).pg) (relOut X r) ∨
    (collision.1 ≠ collision.2 ∧ policy.encode collision.1 = policy.encode collision.2) ∨
    ∃ p, ∃ s b, brkOut X p r = some (s, b) ∧ ((X).meaning p).breaks s b

/-- The published certificate reader succeeds on this exact tuple, or a named
reduction wins on it. No intermediate successful extraction is assumed. -/
def ReplayOutcome (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)
    (o : Decorated) (sib : (i : Fin 4) → Siblings i) : Prop :=
  (∃ c, Reader (ik, log, nonce, some (o, sib)) = some c ∧
    c.original = o ∧ c.siblings = sib ∧ Valid ik log nonce c) ∨
  ReplayBreak (profile := profile) base date pm digest pairing bp2 messageHash keyGen key sign
    issuer point nondegenerate policy ik log o sib

local notation "Outcome" => ReplayOutcome (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy encodeNonce

theorem certificate_or_break_of_pairs
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)
    (o : Decorated) (sib : (i : Fin 4) → Siblings i)
    (hlog : ∀ M ∈ log, policy.admits M) (good : Accepted ik nonce o)
    (pairs : CompatPairs S (X).slot o sib) : Outcome ik log nonce o sib := by
  have hWired := registeredSocket_wired base pairing bp2 O W date pm R messageHash (fun _ => true)
    keyGen key sign issuer point nondegenerate (profile := profile)
  have hDomain : DomOK X := fun z _ => runtimeBbsCore_domain base pairing bp2 O W keyGen key sign
    issuer point nondegenerate z.1
  have hDisclosed : DisclosedOK X policy.encode (Disclosed ∘ Prod.fst) := fun z _ =>
    runtimeBbsCore_disclosed base pairing bp2 O W policy keyGen key sign issuer point nondegenerate checkedMap z.1
  have hIssued : IssLink X policy.encode policy.admits := by
    refine g9RegisteredIssLink (deviceCodec base) V D messageHash base.pedersen tomGT tomHT (fun _ => true)
      C P policy.encode policy.admits base.layout.layout.indexes date.position pm.positions
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ hLength => hLength)
      (fun _ _ hLength hValues => ⟨hLength, hValues⟩) seedChecks ?_
    intro M admitted
    have selected := deviceChecks M admitted
    change IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.indexes (base.layout.layout.position j)))).val)
    simpa only [base.layout.layout.atPosition] using selected
  have result := recovery_cases X policy.encode policy.admits (Disclosed ∘ Prod.fst)
    (socket_coreSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P)
    (socket_plugSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P)
    hWired hDisclosed hDomain hIssued ik log o sib hlog rfl good.2.1 pairs
  rcases result with chk | wins
  · obtain ⟨c, hc, hr, _, hv⟩ := certificate_of_checked base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy encodeNonce deviceChecks
      (ik, log, nonce, some (o, sib)) ⟨o, sib, rfl, rfl, good.2.1, good.2.2, pairs, chk⟩
    change some (o, sib) = some (c.original, c.siblings) at hr
    obtain ⟨ho, hs⟩ := Prod.mk.inj (Option.some.inj hr)
    exact .inl ⟨c, hc, ho.symm, hs.symm, hv⟩
  · exact .inr wins

/-- Equal addresses suffice even when the sibling is presented with a separate
statement. Both checks refer to their actual supplied challenge words. -/
theorem compatPair_of_same_address {m : ℕ} {σ π γ : Fin m → Type} {H Chal Out : Type}
    [DecidableEq Chal] [Fintype Chal] (st : StarSetting m σ π γ H Chal Out)
    (i : Fin m) (slot : PairSlot Chal) (bound : slot.Bound)
    (o : Out) (s : σ i) (p : π i) (c c' : Chal)
    (h₀ : (st.fs i).accepts (st.stmt i o) (st.proof i o) c = true)
    (h₁ : (st.fs i).accepts s p c' = true)
    (same : st.hashOf i o = st.hashIn i s ((st.fs i).firstMsg s p))
    (compat : slot.compat c c' = true) :
    CompatPair (st.fs i) slot (st.stmt i o) (st.proof i o) p := by
  obtain ⟨eq, first⟩ := st.hashIn_inj i _ _ _ _ same
  subst s
  simp only [CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at h₀ h₁
  have ne : c ≠ c' := fun e => by subst c'; rw [(bound c).1] at compat; contradiction
  refine ⟨⟨h₀.1, h₁.1, first, ?_⟩, ?_⟩
  · rw [h₀.2, h₁.2]
    exact ne
  · rw [h₀.2, h₁.2]
    exact compat

/-- A deterministic interface for one accepting original and a single passing
local sibling per slot. There is no assumption about the sibling's other slots. -/
theorem certificate_or_break_of_local_replays
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)
    (o : Decorated) (sib : (i : Fin 4) → Siblings i)
    (hlog : ∀ M ∈ log, policy.admits M) (good : Accepted ik nonce o)
    (s : (i : Fin 4) → Stmt (deviceCodec base) V i) (word : Fin 4 → Answer)
    (pass : ∀ i, ((S).fs i).accepts (s i) (sib i) (word i) = true)
    (same : ∀ i, keys (deviceCodec base) V D i o.1 =
      (S).hashIn i (s i) (((S).fs i).firstMsg (s i) (sib i)))
    (compatible : ∀ i, ((X).slot i).compat (o.2 i) (word i) = true) :
    Outcome ik log nonce o sib := by
  apply certificate_or_break_of_pairs base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce checkedMap seedChecks deviceChecks
    ik log nonce o sib hlog good
  intro i
  refine compatPair_of_same_address S i ((X).slot i)
    (fourSlotBounds profile limbs base.transfer.reps base.transfer.bc i).1 o
    (s i) (sib i) (o.2 i) (word i) ?_ (pass i) ?_ (compatible i)
  · have all := (Bool.and_eq_true_iff.mp good.1).2
    exact (setting_accepts_at (deviceCodec base) V D p256_order_annihilates messageHash
      base.pedersen tomGT tomHT (fun _ => true) i o.1 o.2).trans
        (List.all_eq_true.mp all i (List.mem_finRange i))
  · rw [setting_hashOf]
    exact same i


end DeviceBinding.AcceptedTranscript.G9
