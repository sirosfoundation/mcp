-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeBound

/-! Expose the precise provider game on the one-pass client and the separate contribution of old cells. The residual is evaluated on this client at the fixed registration. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Exposure (Steps)
open Honest.Online
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
variable (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    {S : Type} (a : Steps L N D k S) (notify : S → Bool → S)
    {Nonce : Type} [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw S)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → S → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)


local notation "v" => (pol.encode ∘ m)
local notation "Y" => (v ∘ p.layout.rev)
local notation "name" => polynomial p pm v
local notation "R" => Exposure.reporter hash pm client
  (OnePass.resume p hash pm cyclic a notify Y name) encode P q
variable [Fintype Nonce]

local notation "B" => bound p hash pm cyclic x pol m a notify client encode P q

local notation "old" => Socket.Credential.Exposure.reads a

omit [Fintype Nonce] in
theorem reporter_eq : R p = send p hash pm cyclic a notify Y name client encode P q := rfl

theorem bound_eq (q₁ : ℕ) :
    B q₁ =
      ((q₁ + old + 4*a.length : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
      ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
      (Pr{let z ← challenge p x pol R}[ProviderWin p hash pm x encode z] +
        price a q₁) := rfl

theorem bound_le (q₁ b : ℕ) (cap : ∀ r ∈ a, r.queries ≤ b) :
    B q₁ ≤
      ((q₁ + old + 4*a.length : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
      ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
      (Pr{let z ← challenge p x pol R}[ProviderWin p hash pm x encode z] +
        ((a.length * (q₁ + b) + (4+b) * a.length.choose 2 : ℕ) : ℝ≥0∞) / blsOrder) := by
  rw [bound_eq]
  exact add_le_add le_rfl (add_le_add le_rfl (ceiling a q₁ b cap))

end DeviceBinding.SharpVec.WithPm.OnePass
