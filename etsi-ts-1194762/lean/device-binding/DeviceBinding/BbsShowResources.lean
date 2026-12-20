-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsAfterExtra
import Socket.Credential.PublicProbability

/-! The prefix charge concerns one sample and one simulator, even for many calls. Separate the single opening test and the nonempty native predicate alternative. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
open Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record)
    (nd : ∀ y, e y p.bp₂ = 0 → y = 0)
    (A : Adv p) (a : Steps A.St) (notify : A.St → Bool → A.St)
    (get : A.St → Option Sample) (q₁ q₂ : ℕ)

local notation "C" => registered p
local notation "keys" => (pure (Parameters.signingKey p (DateComparison.Six.nonce 0)) : ProbComp (ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))))
local notation "dummy" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) (_ : Record) =>
    (none : Option (BlsG1 × BLSScalar)))
local notation "V" => BbsDatePm.Config.ports C e
local notation "Stg" => BbsDatePm.setting V (BbsDatePm.Config.check C)
local notation "core" => BbsDatePm.Config.bbs C e keys id dummy nd
local notation "X" => BbsDatePm.socket V (BbsDatePm.Config.check C) (BbsDate.Config.pg (BbsDatePm.Config.toConfig C)) core (BbsDatePm.Config.plugins C e)
local notation "Disc" => (fun z : Submitted => BbsDate.Packet.disclosed (BbsDatePm.Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X (BbsDate.Config.encode (BbsDatePm.Config.toConfig C)) (BbsDate.Config.admits (BbsDatePm.Config.toConfig C)) Disc
local notation "J" => BbsDraw.signer X
local notation "real" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) => enroll e p M a notify)
local notation "front" => (fun i => published p i (M 0) (visibleNym p M))
local notation "sim" => (fun (_ : ConfiguredBbsPublicKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) s t =>
    mimic e a notify s t get front)
local notation "payment" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) s (_ : Table) =>
    fee a s get p.x q₁)
local notation "Q" => Pair.Service.start (Y) A J real
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode

local notation "draw" => Pair.Service.outputs (Y) A (Q) q₂

noncomputable def openingCost : ℝ≥0∞ :=
  Pr{let x ← ((fun z => (Y).scanPedersen z.1.2.2.2) <$> draw)}[
    ∃ c d, x = some (c,d) ∧ c.1 ≠ d.1 ∧
      c.1 • (Y).frame.pg.Y0 + c.2 • (Y).frame.pg.Y1 =
      d.1 • (Y).frame.pg.Y0 + d.2 • (Y).frame.pg.Y1]

noncomputable def dateCost : ℝ≥0∞ :=
  (Y).plugAdv 0 ((fun z => (Y).pluginOut 0 z.1.2.2.2) <$> draw)

theorem reports_eq :
    localLoss (Y) A (Q) q₂ = openingCost e p M nd A a notify q₂ + dateCost e p M nd A a notify q₂ := by
  have inj : Function.Injective (fun c : BLSScalar => c • (Y).frame.pg.Y1) := p.cyclic.1
  have nz : (Y).frame.pg.Y1 ≠ 0 := by
    intro h
    have eq : (1 : BLSScalar) = 0 := inj (by simp [h])
    exact one_ne_zero eq
  have empty : (Y).plugAdv 1 ((fun z => (Y).pluginOut 1 z.1.2.2.2) <$> draw) = 0 := by
    unfold Pair.plugAdv
    rw [prEvent_eq_zero_iff]
    rintro _ _ ⟨_,bad,_⟩
    exact Empty.elim bad
  unfold Pair.Service.localLoss
  rw [Pair.pedAdv_eq_messageBinding _ nz,Fin.sum_univ_two,empty,add_zero]
  rfl


theorem priceBound (q : ℕ) (cap : ∀ r ∈ a, r.queries ≤ q) :
    cost a q₁ ≤
      ((a.length * (q₁ + q) + (3+q) * a.length.choose 2 : ℕ) : ℝ≥0∞) / blsOrder := by
  have E := Session.affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 3
    (a.map Exposure.Round.install) q₁ q (by
      intro r hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      exact cap _ hy)
  simpa only [cost, Exposure.charge, zero_add,List.length_map,mul_zero,div_eq_mul_inv] using E

open MeasureTheory FirstAccepting Rewinding in
theorem continuationCost (stage : ProbComp (A.St × Table)) :
    expRuns (stage >>= read e C A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  let : MeasurableSpace (A.St × Table) := ⊤
  let : MeasurableSpace DateComparison.Six.Challenge := ⊤
  rw [expRuns_eq_expectedCalls,expectedCalls_bind]
  refine (lintegral_mono (g := fun _ => (q₂ : ℝ≥0∞) + 4) ?_).trans (by simp)
  intro x
  change expectedCalls (read e C A q₂ x) ≤ _
  rw [read,expectedCalls_bind]
  refine (lintegral_mono (g := fun _ => (q₂ : ℝ≥0∞) + 4) ?_).trans (by simp)
  intro n
  dsimp only
  rw [← expRuns_eq_expectedCalls]
  exact (extract_cost (Stg) (fun _ => slot1 bbsScalarView BbsDate.ell)
    1 (BbsDatePm.mult V (C).check) q₂ (phase2Prover A x.1 x.2 n)).trans
      (le_of_eq (by push_cast; ring))

end DeviceBinding.BbsShows
