-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateRecord
import DeviceBinding.DateSelectedSix

/-! # Two installations of the signed DATE recovery contract

The fixed BBS registration uses its actual scalar and domain. The PS
issuer is sampled and selects the installed context. Neither security
experiment is an input to the other. The legacy signing field needed
to construct the BBS adapter is immaterial to the fresh-draw signer.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

open BbsDate AnonymousEnrollment

variable (p : Parameters) (n : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (nd : ∀ a, e a p.bp₂ = 0 → a = 0)

noncomputable def registeredKey : Unit → ConfiguredBbsSigningKey (bb p n).setup :=
  fun _ => p.signingKey n

local notation "B" => bb p n
local notation "P" => config p
local notation "bIssuer" => (pure () : ProbComp Unit)
local notation "kB" => registeredKey p n
local notation "V" => BbsDate.Config.ports B e
local notation "enc" => (fun i => Subtype.val (packed i))

variable (legacy : Unit → Record → Option (BlsG1 × BLSScalar))

local notation "X" => BbsDate.socket V (BbsDate.Config.check B) (BbsDate.Config.pg B)
  (BbsDate.Config.bbs B e bIssuer kB legacy nd) (BbsDate.Config.plugin B e)
local notation "RB" => bbsSlot e B bIssuer kB legacy nd
local notation "RP" => ByIssuer.slot P contextPs e

theorem provision :
    (B).setup.provisionKey p.x = some (kB ()) ∧
    (kB ()).publicKey = (B).issuer ∧ (kB ()).domain = p.domain :=
  ⟨p.key_provisioned n,rfl,rfl⟩

omit [DecidableEq (PSDate.Address GT 6 2 1)] in
theorem drawn (M : Record) (a : BLSScalar) :
    (BbsDraw.signer X).returns () a M =
      checkedBbsSign p.gen p.domain p.x a M := rfl

variable (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 BLSScalar Challenge
      (Decorated (Packet 6 2 BLSScalar)) (ConfiguredBbsPublicKey (bb p n).setup) 6)
    (D : UnfAdv (PSDate.Address GT 6 2 1) FieldWord BlsG1 BlsG1 BLSScalar Challenge
      (Decorated (PSDate.Packet 6 2 1 BLSScalar)) VectorKey 6)

theorem recovery (b₁ b₂ sb p₁ p₂ sp : ℕ)
    (bs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) sb)
    (bh : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) b₁)
    (bq : ∀ st i, IsQueryBoundP (A.phase2 st i) (· matches .inr _) b₂)
    (ps : ∀ pk, IsQueryBoundP (D.phase1 pk) (fun q => q.isRight = true) sp)
    (ph : ∀ pk, IsQueryBoundP (D.phase1 pk) (· matches .inl (.inr _)) p₁)
    (pq : ∀ st i, IsQueryBoundP (D.phase2 st i) (· matches .inr _) p₂) :
    (RB).index = 1 ∧ (RP).index = 1 ∧ (RB).lo = (RP).lo ∧ (RB).hi = (RP).hi ∧
    (RB).Contract (BbsDraw.signer X) A b₁ b₂ sb ((B).binds e enc) ∧
    (RP).Contract ((P).signer e base) D p₁ p₂ sp (PSDate.Config.binds enc) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · exact (RB).contract _ A b₁ b₂ sb _
      (bbs_recovery e enc B bIssuer kB legacy nd A b₁ b₂ sb packed_injective bs
        (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (bh pk))
        (fun st i => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (bq st i))) bs
  · exact (RP).contract _ D p₁ p₂ sp _
      (ByIssuer.recovery P contextPs e enc base D p₁ p₂ sp packed_injective ps
        (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (ph pk))
        (fun st i => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (pq st i))) ps

end DeviceBinding.DateComparison.Six
