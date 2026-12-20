-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePsObserved
import Socket.Credential.HeldReport

/-! # One PS issuance followed by an adaptive sequence

The two applications share the key and signing laws. The public experiment
takes only a public key generator, a public kernel and the observer.
Each prior cover is a function of public history available before the fresh
commitments. It need only cover the addresses at the current request.
-/

namespace DeviceBinding.HeldPs
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open DateComparison.Six (Record VectorKey)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Owner := PSDate.Holder 6 BLSScalar
abbrev Profile := PSDate.Config 6 2 1 BLSScalar

variable (C : Profile) (M : Record) {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

local notation "J" => C.signer e base

/-- On admission the signer always returns the signature in this holder. -/
noncomputable def issued : ProbComp (VectorKey × Owner) := do
  let k ← (J).keyGen
  let u ← (J).draw k
  pure (PS.publicKey C.base k,C.issuedHolder base M k u)

theorem supported {z} (hz : z ∈ support (issued C M e base)) :
    ∃ (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ),
      z = (PS.publicKey C.base k,C.issuedHolder base M k u) := by
  simp only [issued,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,u,_,rfl⟩ := hz
  exact ⟨k,u,rfl⟩

theorem marginal : Prod.fst <$> issued C M e base =ᵈ C.publicKeys := by
  unfold issued
  rw [map_bind,PSDate.Config.publicKeys,map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right (J).keyGen fun k => ?_
  rw [map_bind]
  simp only [map_pure]
  exact EvalDistEq.bind_const _ _

variable {H S Y : Type}
abbrev Plan (S H Y : Type) := VectorKey → List (Session.Round S H FieldWord Nonce Y)
abbrev Start (H : Type) := VectorKey → Cache H FieldWord
abbrev Cover (H : Type) := VectorKey → Nonce → Cache H FieldWord → Finset H

noncomputable def price (prior : Cover H) (pk : VectorKey) (i : Nonce)
    (t : Cache H FieldWord) : ℝ≥0∞ :=
  ((prior pk i t).card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹

variable [DecidableEq H]
    (real : Owner → Session.Kernel Nonce (Cache H FieldWord) Y)
    (model : VectorKey → Session.Kernel Nonce (Cache H FieldWord) Y)
    (covers : VectorKey → Nonce → Cache H FieldWord → Finset H → Prop)
    (rounds : Plan S H Y) (s : VectorKey → S) (initial : Start H) (prior : Cover H)

def OnReal : Prop := ∀ (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ),
  let pk := PS.publicKey C.base k
  Session.OnPath (real (C.issuedHolder base M k u)) (fun i t => covers pk i t (prior pk i t))
    ((rounds pk).map Session.Round.step) (s pk) (initial pk)

noncomputable def run :=
  Session.Held.presented (fun _ => real) rounds s initial (issued C M e base)

theorem compare
    (one : ∀ (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ) i t f,
      let pk := PS.publicKey C.base k
      covers pk i t f →
        Session.tv (real (C.issuedHolder base M k u) i t) (model pk i t) ≤
          (f.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹)
    (path : OnReal C M base real covers rounds s initial prior) :
    Session.tv (run C M e base real rounds s initial)
      (Session.Held.simulated model rounds s initial C.publicKeys) ≤
      Session.average (run C M e base real rounds s initial) (Session.Held.cost (price prior)) := by
  refine Session.Held.history (fun _ => real) model rounds s initial C.publicKeys (price prior)
    (fun pk _ i t => covers pk i t (prior pk i t)) _ (marginal C M e base) ?_ ?_
  · intro z hz
    obtain ⟨k,u,rfl⟩ := supported C M e base hz
    intro i t h
    exact one k u i t _ h
  · intro z hz
    obtain ⟨k,u,rfl⟩ := supported C M e base hz
    exact path k u

end DeviceBinding.HeldPs
