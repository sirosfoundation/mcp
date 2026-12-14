-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicReplayCertificate

/-! # Public G9 recovery with table-dependent issuer and scope reads

A replay may change the issuer's domain callback and the pseudonym setup.
The BBS address already commits to the resulting domain. For the pseudonym
replay we must retain the selected scope and its interpretations. The fixed
pseudonym base point is forced by its readback in both configurations.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)

/-- The public XMD hash-to-scalar callback used when rereading issuer domains. -/
def publicScalarHash (table : ByteArray → BindingDigest) : BbsHashToScalar := fun dst text =>
  some (bbsScalarView (toFieldWord (fixedExpand table (bytes text) (bytes dst))))

/-- An independent registered presentation. Only the local slot will be checked.
The callback for its BBS domain is evaluated on this replay's SHA table. -/
structure PublicReplay where
  sha : ByteArray → BindingDigest
  shake : ByteArray → Prefix128
  scope : PolynomialPseudonymPortConfig coreCount k
  output : RegisteredWireOutput {base with hashToScalar := publicScalarHash sha} date scope sha

/-- Fixed request context and decoded PM operands for the one selected nym replay. -/
def SameScope (other : PolynomialPseudonymPortConfig coreCount k) : Prop :=
  pm.context = other.context ∧ pm.scopePoint = other.scopePoint ∧ pm.scopeScalar = other.scopeScalar

theorem SameScope.transport {pm other : PolynomialPseudonymPortConfig coreCount k}
    (h : SameScope pm other) (pg : PedGens BlsG1) :
    pm.fs pg = other.fs pg ∧ pm.payload = other.payload := by
  have eq := Option.some.inj (pm.basePointRead.symm.trans other.basePointRead)
  rcases h with ⟨ctx, op, z⟩
  cases pm
  cases other
  dsimp only at ctx op z eq
  subst_vars
  exact ⟨rfl, rfl⟩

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
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Outcome" => ReplayOutcome (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy encodeNonce

variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)

namespace PublicReplay

variable {base date} (r : PublicReplay (k := k) base date)
abbrev request := {base with hashToScalar := publicScalarHash r.sha}
local notation "B" => request r
local notation "T" => RegisteredWireOutput B date r.scope r.sha
local notation "Source" => (fun o : T => RegisteredWireOutput.original o)
local notation "Ports" => registeredScalarPorts B pairing bp2 Source (fun o : T => RegisteredWireOutput.width o)
  date r.scope (originalScalarReads B date r.scope r.sha)
local notation "Dev" => runtimeDevicePort B Source
local notation "Scene" => setting (profile := profile) (deviceCodec B) Ports Dev p256_order_annihilates
  MsgHash(r.sha) base.pedersen tomGT tomHT (fun _ => true)
local notation "Words" => publicWords (profile := profile) B date r.scope r.sha pairing bp2 r.shake fits
local notation "Decorate" => (r.output, Words r.output)

noncomputable def address (i : Fin 4) : Key :=
  keys (deviceCodec B) Ports Dev i r.output

noncomputable def word (i : Fin 4) : Answer := Words r.output i

def passes (i : Fin 4) : Prop :=
  publicCheckAt (profile := profile) B date r.scope r.sha pairing bp2 r.shake fits i r.output

noncomputable def statement (i : Fin 4) : Stmt (deviceCodec base) V i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Ports 0).statement r.output
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact (Ports 1).statement r.output
    · refine Fin.cases ?_ (fun m => ?_) l
      · exact (Ports 2).statement r.output
      · refine Fin.cases ?_ (fun n => Fin.elim0 n) m
        exact (Dev).statement r.output

noncomputable def proof (i : Fin 4) : Siblings i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Scene).proof 0 Decorate
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact (Scene).proof 1 Decorate
    · refine Fin.cases ?_ (fun m => ?_) l
      · exact (Scene).proof 2 Decorate
      · refine Fin.cases ?_ (fun n => Fin.elim0 n) m
        exact (Scene).proof 3 Decorate

local notation "RS" => statement pm digest pairing bp2 r
local notation "RP" => proof (profile := profile) pm digest pairing bp2 fits r

theorem retained (i : Fin 4) (scopeEq : i = 2 → SameScope pm r.scope) :
    (S).hashIn i (RS i) (((S).fs i).firstMsg (RS i) (RP i)) = address pairing bp2 r i := by
  fin_cases i
  · rfl
  · rfl
  · obtain ⟨fs, payload⟩ := (scopeEq rfl).transport base.pedersen
    let s := r.output.scalarResult.pseudonymStatement
    let p := r.output.scalarResult.pseudonymProof
    change scalarKey 2 (pm.payload s ((pm.fs base.pedersen).firstMsg s p)) =
      scalarKey 2 (r.scope.payload s ((r.scope.fs base.pedersen).firstMsg s p))
    rw [fs, payload]
  · rfl

theorem local_accepts (i : Fin 4) (pass : passes (profile := profile) pairing bp2 fits r i)
    (scopeEq : i = 2 → SameScope pm r.scope)
    (retain : i = 3 → MsgHash(r.sha) ((Dev).statement r.output).val =
      messageHash ((Dev).statement r.output).val) :
    ((S).fs i).accepts (RS i) (RP i) (word pairing bp2 fits r i) = true := by
  have check := publicCheckAt_accepts B date r.scope r.sha pairing bp2 r.shake fits i r.output pass
  fin_cases i
  · exact check
  · exact check
  · let s := r.output.scalarResult.pseudonymStatement
    let p := r.output.scalarResult.pseudonymProof
    let w := Words r.output 2
    change (compactFSWithPadding (Equiv.refl Answer) (compactScalarWordFS (pm.fs base.pedersen))).accepts
      s ((p, w.1), w.2) w = true
    rw [((scopeEq rfl).transport base.pedersen).1]
    exact check
  · have hc := nativeDeviceFS_checks_congr_hash p256_order_annihilates base.pedersen tomGT tomHT
      messageHash MsgHash(r.sha)
      ((deviceCodec base).nativeStatement ((Dev).statement r.output) base.transfer.bx)
      ((deviceCodec base).toMixed ((Dev).statement r.output)
        ⟨(Dev).first r.output, (Dev).response r.output, Words r.output 3⟩).1 (retain rfl).symm
    exact (congrArg (fun b => b && decide (Words r.output 3 = Words r.output 3)) hc).trans check

end PublicReplay

variable (replays : Fin 4 → PublicReplay (k := k) base date)

local notation "Words" => publicWords (profile := profile) base date pm digest pairing bp2 shake fits
local notation "RWords" => (fun i => PublicReplay.word (profile := profile) pairing bp2 fits (replays i) i)
local notation "Proofs" => (fun i => PublicReplay.proof (profile := profile) pm digest pairing bp2 fits (replays i) i)

/-- Issuer domain transport is supplied by the BBS retained address. The
pseudonym equation additionally uses the decoded scope point and scalar.
Signed-message agreement is needed only for the EPH replay. -/
theorem certificate_or_break_of_retabled_replays
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (ik : K) (log : List (Fin L → RawIssuerMessage)) (nonce : Nonce)
    (o : Output) (hlog : ∀ M ∈ log, policy.admits M)
    (good : Accepted ik nonce (o, Words o))
    (pass : ∀ i, (replays i).passes (profile := profile) pairing bp2 fits i)
    (same : ∀ i, keys (deviceCodec base) V D i o = (replays i).address pairing bp2 i)
    (scopeEq : SameScope pm (replays 2).scope)
    (retain : MsgHash((replays 3).sha) ((D).statement o).val = messageHash ((D).statement o).val)
    (compatible : ReplayCompatible base (Words o) RWords) :
    Outcome ik log nonce (o, Words o) Proofs := by
  refine certificate_or_break_of_local_replays base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce checkedMap seedChecks deviceChecks
    ik log nonce (o, Words o) Proofs hlog good
    (fun i => (replays i).statement pm digest pairing bp2 i) RWords ?_ ?_ (replayCompatible_slots base _ _ compatible)
  · intro i
    refine (replays i).local_accepts pm digest pairing bp2 fits i (pass i) ?_ ?_
    · rintro rfl
      exact scopeEq
    · rintro rfl
      let r := replays 3
      let b := {base with hashToScalar := publicScalarHash r.sha}
      let dev := runtimeDevicePort b (fun o : RegisteredWireOutput b date r.scope r.sha => o.original)
      have message := ((deviceCodec base).mixedHashIn_inj
        (s := (D).statement o) (s' := dev.statement r.output)
        (c := (D).first o) (c' := dev.first r.output) (same 3)).1
      exact (congrArg (fun s => MsgHash(r.sha) (Subtype.val s)) message).symm.trans
        (retain.trans (congrArg (fun s => messageHash (Subtype.val s)) message))
  · intro i
    exact (same i).trans ((replays i).retained (profile := profile) pm digest pairing bp2 fits i
      (by rintro rfl; exact scopeEq)).symm

end DeviceBinding.AcceptedTranscript.G9
