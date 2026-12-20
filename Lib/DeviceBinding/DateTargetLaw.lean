-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateProjection
import DeviceBinding.DateCoreRestore

/-! # Target reconstruction at the actual PS issuer

Use one total continuation for both laws. It computes a PS header from
the key and uses both visible commitments before the first lookup.
Neither the signing scalar nor the actual signature is an input. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open ENNReal
variable (p : Parameters) (M : Record) (i : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)
    (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
local notation "K" => PS.publicKey p.bp₂ k
local notation "C" => pp p K
local notation "W" => PSDate.Config.issuedHolder C base M k u
local notation "Dg" => recipePs p.digest
local notation "n" => pluginNonce i

noncomputable def restore (shown : BLSScalar) (pk : VectorKey)
    (a : Atom) : ProbComp (PSDate.Config.Result GT 6 2 1 BLSScalar) :=
  let X := pp p pk
  let h := recipePs p.digest pk X.context (pluginNonce i) a.1
  X.rebuildCore e base.val τ ⟨pk,fun _ => shown,pluginNonce i,h⟩ a.1 a.2

theorem actual (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior) :
    Session.tv ((C).rebuilt e p.cyclic W n Dg τ)
      (source p M i >>= restore p i e base τ (M 0) K) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  have ok := (C).issuedValid e base M ready.lo ready.hi k u
  have H := (C).current e p.cyclic W n Dg base.val τ gen ok prior (cover K i)
  simp only [source, bind_assoc, pure_bind]
  exact H

theorem simulated (shown : BLSScalar) :
    (surrogate p i >>= restore p i e base τ shown K) =ᵈ
      (C).rebuildSim e p.cyclic n Dg base.val τ K (fun _ => shown) := by
  simp only [surrogate,PSDate.Config.rebuildSim,bind_assoc,pure_bind,bind_map_left]
  refine EvalDistEq.bind_right _ fun r => ?_
  let v := dummy p r
  let h := Dg K (C).context n v
  exact ((C).fakeRestore e p.cyclic base.val τ ⟨K,fun _ => shown,n,h⟩ v).symm

end DeviceBinding.DateComparison.Six.Transfer
