-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowLedger

/-! # Bound the expected exposure charge from the public budgets -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open TripleAttribution.ByIssuer
open Pair.Service

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N]
    (M : Record) (A : Adv GT N) (a : Plan GT A.St)
    (q₂ : ℕ)
local notation "real" => (fun k => service e base p M k a)
local notation "sim" => mimic e base a (published p) (M 0) (visibleNym p M)
local notation "Q" => Pair.Service.start (U) A J real

local notation "client" => publicClient e base A a q₂ P R (published p) (M 0) (visibleNym p M)

omit [SampleableType N] in
theorem exposure_le (s q₁ r b : ℕ) (ready : (P).Ready M) (capacity : Capacity a r b)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    exposureCost e base p M A a ≤
      ((r * (q₁ + b) + 3 * r.choose 2 : ℕ) : ℝ≥0∞) / blsOrder := by
  rw [exposure_eq]
  refine Session.average_le _ _ fun z hz => ?_
  have size := initial_size (U) A J s hs q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hq₁ pk)) hz
  obtain ⟨k,st,t,log⟩ := z
  let pk := PS.publicKey p.bp₂ k
  change Session.average (service e base p M k a st t) _ ≤ _
  refine Session.average_le _ _ fun y hy => ?_
  rw [service_law e base p M k a st t ready] at hy
  simp only [mem_support_bind_iff,support_map] at hy
  obtain ⟨u,_,h,hh,rfl⟩ := hy
  let w := (config p).issuedHolder base M k u
  have v : (right p w.key).Valid e w := (fresh p M e base k u ready).2.2.1
  refine (ledger_le p pk _ (growth e p w v) (a pk) st t q₁ size hh).trans ?_
  obtain ⟨len,obs⟩ := capacity pk
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  have pairs : (a pk).length.choose 2 ≤ r.choose 2 := by
    clear capacity
    induction r, len using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      rw [Nat.choose_succ_succ]
      exact ih.trans (Nat.le_add_left _ _)
  exact Nat.add_le_add (Nat.mul_le_mul len (Nat.add_le_add_left obs _))
    (Nat.mul_le_mul_left _ pairs)

end DeviceBinding.HonestShows
