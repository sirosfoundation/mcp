-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePublicTest
import DeviceBinding.DateTwinRecovery

/-! # Public recomputation in each six-message DATE recovery experiment

Use the registered BBS public point or the sampled PS vector key to
frame the context. Recompute the digest from the challenge nonce and
both submitted commitments. These tests use no issuer exponent, hidden
record or signing randomness. They impose no equations on the public
digest function and perform no logical-oracle reads. -/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
open BbsDate AnonymousEnrollment

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def bbsPublic {setup : BbsIssuerSetup 6} (digest : ByteArray → BindingDigest)
    (key : ConfiguredBbsPublicKey setup) (i : Challenge)
    (o : Decorated (Packet 6 2 BLSScalar)) : Prop :=
  octets o.1.statement.nonce.val = (packed i).val ∧
  o.1.digest = digestAt digest (contextBbs key.point) (packed i) o.1.statement.fields.commitments

def psPublic (digest : ByteArray → BindingDigest) (key : VectorKey)
    (i : Challenge) (o : Decorated (PSDate.Packet 6 2 1 BLSScalar)) : Prop :=
  o.1.issuer = key ∧ o.1.nonce = packed i ∧
  o.1.digest = digestAt digest (contextPs key) (packed i) o.1.commitments

variable (p : Parameters)

/-- Every packet actually released by the one-attempt BBS wallet
satisfies this test, regardless of earlier cache entries. No packet
is assigned to a rejection. -/
theorem bbs_released (i : Challenge) (M : Record) (a : BlsG1) (c : BLSScalar) (σ : BTable)
    {z} (hz : z ∈ support ((input p (nonce i) M 0).rebuilt
      (DatePm.Ordered.witness p (nonce i) M a c) (recipeBbs p.digest) σ))
    {o} (released : z.1 = some o) :
    bbsPublic p.digest (bb p (nonce i)).issuer i o := by
  obtain ⟨same,digest⟩ := rebuilt_fields _ _ _ _ hz released
  have equ : ((bb p (nonce i)).dateView o.1).nonce = packed i := by
    rw [← same_nonce p i M]
    apply Subtype.ext
    change octets o.1.statement.nonce.val = octets (input p (nonce i) M 0).nonce.val
    rw [same]
  rw [equ] at digest
  exact ⟨congrArg Subtype.val equ,digest⟩

variable (n : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (nd : ∀ a, e a p.bp₂ = 0 → a = 0)

local notation "B" => bb p n
local notation "P" => config p
local notation "bIssuer" => (pure () : ProbComp Unit)
local notation "kB" => registeredKey p n
local notation "V" => BbsDate.Config.ports B e
local notation "enc" => (fun i => Subtype.val (packed i))
local notation "PSX" => ByIssuer.pair P contextPs e

omit [DecidableEq GT] in
theorem ps_live (M : Record) (t : (config p).Tape)
    (admitted : (P).admits M) (lo : (P).date.lo ≤ (M 1).val) (hi : (M 1).val ≤ (P).date.hi) :
    Pr{let z ← (PSX).onlineOriginal ((P).signer e base) (live p e M t)}[
      (PSX).Accepted (PSDate.Config.binds enc) z ∧ z.2.1 = [M] ∧
      psPublic p.digest (PS.publicKey p.bp₂ z.1) z.2.2.1 z.2.2.2.1] = 1 := by
  have law := ByIssuer.actual P contextPs e base p.cyclic M packed (recipePs p.digest)
    t admitted lo hi
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  obtain ⟨acc,record,digest⟩ := (prEvent_eq_one_iff _ _).mp law z hz
  obtain ⟨key,_,challenge⟩ := ByIssuer.key_of_accept P contextPs e enc acc
  exact ⟨acc,record,key,Subtype.ext challenge,digest⟩

variable (legacy : Unit → Record → Option (BlsG1 × BLSScalar))

local notation "X" => BbsDate.socket V (BbsDate.Config.check B) (BbsDate.Config.pg B)
  (BbsDate.Config.bbs B e bIssuer kB legacy nd) (BbsDate.Config.plugin B e)
local notation "RB" => bbsSlot e B bIssuer kB legacy nd
local notation "RP" => ByIssuer.slot P contextPs e

variable (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 BLSScalar Challenge
      (Decorated (Packet 6 2 BLSScalar)) (ConfiguredBbsPublicKey (bb p n).setup) 6)
    (D : UnfAdv (PSDate.Address GT 6 2 1) FieldWord BlsG1 BlsG1 BLSScalar Challenge
      (Decorated (PSDate.Packet 6 2 1 BLSScalar)) VectorKey 6)

/-- The two original games have their own issuer, reductions and query
budgets. The registration argument n does not select the challenge.
Each public test uses the nonce sampled after its own signing phase. -/
theorem recomputedRecovery (b₁ b₂ sb p₁ p₂ sp : ℕ)
    (bs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) sb)
    (bh : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) b₁)
    (bq : ∀ st i, IsQueryBoundP (A.phase2 st i) (· matches .inr _) b₂)
    (ps : ∀ pk, IsQueryBoundP (D.phase1 pk) (fun q => q.isRight = true) sp)
    (ph : ∀ pk, IsQueryBoundP (D.phase1 pk) (· matches .inl (.inr _)) p₁)
    (pq : ∀ st i, IsQueryBoundP (D.phase2 st i) (· matches .inr _) p₂) :
    (RB).index = 1 ∧ (RP).index = 1 ∧ (RB).lo = (RP).lo ∧ (RB).hi = (RP).hi ∧
    (RB).Tested (BbsDraw.signer X) A b₁ b₂ sb ((B).binds e enc) (bbsPublic p.digest) ∧
    (RP).Tested ((P).signer e base) D p₁ p₂ sp (PSDate.Config.binds enc) (psPublic p.digest) := by
  obtain ⟨left,right,lo,hi,bbs,psResult⟩ :=
    recovery p n e base nd legacy A D b₁ b₂ sb p₁ p₂ sp bs bh bq ps ph pq
  exact ⟨left,right,lo,hi,(RB).strengthen _ _ _ _ _ _ _ bbs,
    (RP).strengthen _ _ _ _ _ _ _ psResult⟩

end DeviceBinding.DateComparison.Six
