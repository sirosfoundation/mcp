-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateProfileFields
import DeviceBinding.DatePsObserved

/-! # Rebuild a DATE query at the target issuer

Couple the two first reads by one wide word only when both addresses
are empty. Each side keeps its own address and all previous responses.
The proof and its wide reply agree even when the digests differ. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Payload := PSDate.Privacy.RawDate × FieldWord

def readAt {H : Type} [DecidableEq H] (c : Cache H FieldWord) (x : H)
    (out : FieldWord → Payload) : ProbComp (Payload × Cache H FieldWord) :=
  (fun z => (out z.1,z.2)) <$> (roStep x).run c

theorem fresh {H : Type} [DecidableEq H] (c : Cache H FieldWord) (x : H)
    (out : FieldWord → Payload) (h : c x = none) :
    readAt c x out = (do
      let v ← $ᵗ FieldWord
      pure (out v,Function.update c x (some v))) := by
  simp only [readAt,PSDate.Config.fresh_step c x h,map_bind,map_pure]

theorem repeatRead {H : Type} [DecidableEq H] (c : Cache H FieldWord) (x : H)
    (out : FieldWord → Payload) (v : FieldWord) (h : c x = some v) :
    readAt c x out = pure (out v,c) := by
  simp [readAt,roStep,h,StateT.run_bind,StateT.run_get]

variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
    (t : (pp p (PS.publicKey p.bp₂ sk)).Tape) (right : FieldWord)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    [DecidableEq (PSDate.Address GT 6 2 1)]
local notation "K" => PS.publicKey p.bp₂ sk
local notation "P" => pp p K
local notation "W" => DatePm.Ordered.witness p n M a c
local notation "Y" => PSDate.Config.issuedHolder P base M sk u
local notation "S" => input p n M 0
local notation "U" => BbsDate.Config.Single.opened W t.opening

theorem retarget (σ : BTable) (τ : PTable GT) :
    let nb := (S).ds.nonce
    let db := digestAt p.digest (bb p n).context nb ((S).actual W t.opening)
    let dp := digestAt p.digest (P).context nb ((P).vector Y t.opening)
    let b := ((S).route (recipeBbs p.digest) ((S).actual W t.opening)).install
      ((S).actual W t.opening)
    let x := b.dateAddress U t.date
    let y := (P).queries Y nb dp t e p.cyclic 1
    let old := b.dateAnswer U t.date
    let new := fun v => (((P).answer Y nb dp t p.cyclic
      (PSDate.Config.words right v)).1.dateProof,v)
    (y = .inr x.2 ↔ db = dp) ∧ old = new ∧
    (σ x = none → τ y = none →
      readAt σ x old = (do
        let v ← $ᵗ FieldWord
        pure (old v,Function.update σ x (some v))) ∧
      readAt τ y new = (do
        let v ← $ᵗ FieldWord
        pure (old v,Function.update τ y (some v)))) := by
  refine ⟨(actual_queries_iff p n M a c base sk u t 0 e).2, rfl, ?_⟩
  intro l r
  exact ⟨fresh _ _ _ l,fresh _ _ _ r⟩

end DeviceBinding.DateComparison.Six.Transfer
