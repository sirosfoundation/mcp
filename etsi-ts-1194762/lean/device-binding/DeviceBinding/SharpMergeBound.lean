-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeService
import DeviceBinding.SharpMergeComparison

/-! Keep the original and the extracted packet laws of the keyed game. Only the comparison client and its explicit contact fee change. -/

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
local notation "ideal" => OnePass.resume p hash pm cyclic a notify Y name
local notation "R" => send p hash pm cyclic a notify Y name client encode P q
variable [Fintype Nonce]

noncomputable def bound (q₁ : ℕ) :=
  Exposure.withFee p hash pm x pol a ideal (price a q₁) client encode P q q₁

local notation "B" => bound p hash pm cyclic x pol m a notify client encode P q
variable (setup : Setup p x) (ok : Admissible p pol m pk h)
    (extra : Extra p pm (pol.encode ∘ m)) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (limited : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)

local notation "T" => Exposure.keep p hash pm cyclic x pol m pk h a notify client encode P q
local notation "O" => Exposure.play p hash pm cyclic x pol m pk h a notify client encode P


include setup ok extra seed inj hq limited hs in
theorem afterShows :
    (Blocks.project <$> T =ᵈ O) ∧
    (∀ r ∈ support T, History p x pol client s r.1.1.2 ∧
      ∃ d ∈ support ($ᵗ BLSScalar), r.1.1.1.1 = (Honest.issue p x pol m pk d).toList) ∧
    Pr{let r ← T}[Miss p hash pm x encode (Exposure.erase r)] ≤ B q₁ ∧
    Pr{let r ← T}[Exposure.fresh encode r.1.1.1 r.1.2.1 r.1.2.2.1 ∧
      Miss p hash pm x encode (Exposure.erase r)] ≤ B q₁ ∧
    Pr{let z ← O}[Exposure.fresh encode z.1.1 z.2.1 z.2.2 ∧
      Unsupported p hash pm x encode (z.1.2,z.2)] ≤ B q₁ ∧
    IsQueryBoundP R (fun u => u.isRight = true) s ∧
    expRuns T ≤ (q : ℝ≥0∞) + 9 := by
  exact Exposure.afterComparison p hash pm cyclic x pol m pk h a notify ideal (price a q₁)
    client encode P q seed inj q₁ hq limited s hs
    (fun st t sz => comparison p hash pm cyclic x pol m pk h a notify st t setup ok extra q₁ sz)

end DeviceBinding.SharpVec.WithPm.OnePass
