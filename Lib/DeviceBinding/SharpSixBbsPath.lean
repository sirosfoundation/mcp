-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixBbs

/-! A supported success at each fixed challenge in the original BBS
experiment. The issued signature comes from the same raw-vector
success bound. The verifier performs its two actual post-wallet reads. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Parameters) (M : Record) (a : BlsG1) (c : BLSScalar) (i : Challenge)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => bb p (nonce i)
local notation "S" => input p (nonce i) M 0
local notation "W" => DatePm.Ordered.witness p (nonce i) M a c
local notation "V" => BbsDate.setting (BbsDate.Config.ports B e) (BbsDate.Config.check B)
local notation "Wallet" => BbsDate.Config.Single.rebuilt S W (recipeBbs p.digest) (fun _ => none)

abbrev BResult := Report BbsDate.Addresses (BbsDate.Packet 6 2 BLSScalar)

def BbsPath : Prop :=
  ∃ (y : BResult) (o : BbsDate.Decorated (BbsDate.Packet 6 2 BLSScalar)),
    let z := some (M,(a,c),nonce i,y)
    z ∈ support (signBbs p M bbsNonce e) ∧ bbsOK p M z ∧
    y.1.1 = some o ∧ y.2.1 = some true ∧ y.2.2 = y.1.2 ∧
    (B).dateView o.1 = ⟨o.1.statement.fields.commitments 0,
      digestAt p.digest (contextBbs (B).issuer.point) (packed i) o.1.statement.fields.commitments,
      packed i⟩

theorem exponent (s : BLSScalar) : s ∈ support BbsDraw.exponents := by
  have pos : 0 < Pr{let z ← BbsDraw.exponents}[z = s] := by
    rw [BbsDraw.point]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  obtain ⟨_,h,rfl⟩ := (prEvent_pos_iff _ _).mp pos
  exact h

theorem bbs_path (one : M 1 = 1) (ok : Signed p M a c) :
    BbsPath p M a c i e := by
  have ready := ready_bbs p M a c (nonce i) one ok
  have bound := bbs_rebuilt_decision S W (recipeBbs p.digest) (fun _ => none) e
    (layout p (nonce i) M 0) ready ∅ (fun _ _ h => nomatch h)
  simp only [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at bound
  have lt : Pr{let z ← recorded V Wallet}[z.2.1 ≠ some true] < 1 :=
    (bound.trans ((le_self_add.trans le_add_self).trans (DatePm.six 2 (by decide)))).trans_lt small
  obtain ⟨y,hy,yes⟩ := witness_of_bound (recorded V Wallet) (fun z => z.2.1 = some true) lt
  have lift : some (M,(a,c),nonce i,y) ∈ support (signBbs p M bbsNonce e) := by
    unfold signBbs BbsDraw.issue
    rw [mem_support_bind_iff]
    refine ⟨c,exponent c,?_⟩
    rw [ok.1]
    simp only [afterBbs,mem_support_bind_iff,support_map,support_pure,Set.mem_singleton_iff]
    refine ⟨(nonce i,y),⟨nonce i,?_,y,hy,rfl⟩,rfl⟩
    rw [bbsNonce,support_map]
    exact ⟨i,mem_support_uniformSample _,rfl⟩
  have stable := fun z hz => bbs_rebuilt_stable S W (recipeBbs p.digest) (fun _ => none) e
    (layout p (nonce i) M 0) ready (z := z) hz
  rw [recorded_law V (fun _ => none) Wallet stable,support_map] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨o,ho⟩ : ∃ o, u.1 = some o := by
    cases h : u.1
    · simp [h] at yes
    · exact ⟨_,rfl⟩
  obtain ⟨n,d⟩ := rebuilt_fields S W (recipeBbs p.digest) (fun _ => none) hu ho
  have eq : ((B).dateView o.1).nonce = packed i := by
    apply Subtype.ext
    change octets o.1.statement.nonce.val = _
    rw [n]
    rfl
  rw [eq] at d
  refine ⟨_,o,lift,⟨rfl,ok.1,ok.2,yes⟩,ho,yes,rfl,?_⟩
  exact congrArg₂ (DateRangePortStatement.mk (o.1.statement.fields.commitments 0)) d eq

end DeviceBinding.DateComparison.Six.Sharp
