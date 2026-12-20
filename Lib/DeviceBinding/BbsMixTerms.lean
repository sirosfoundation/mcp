-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixSwitch
import DeviceBinding.BbsMixMarginal

/-! The installed scan terms are distinct-message opening conflict and the DATE alternative. The pseudonym has an empty alternative type. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)
variable (nd : ∀ y, e y p.bp₂ = 0 → y = 0) (A : Adv p)
    {n : ℕ} (a : Schedule (good p) n A.St) (q₂ : ℕ)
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
local notation "K" => p.signingKey (DateComparison.Six.nonce 0)
local notation "Prog" => proceed e C A (good p) a (front p) q₂
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode
local notation "E" => execute e p a
local notation "Finish" => finish e C A (good p) q₂
local notation "Reporter" => reporter e C A (good p) a (front p) q₂
local notation "request" => auxiliary p.gen p.domain
local notation "Q" => resume e p A a
local notation "T" => retained e p nd A a q₂
local notation "O" => submitted e p nd A a
local notation "Rcv" => Recovered e p nd
local notation "Wins" => Pair.Accepted (Y) Binds
local notation "draw" => Pair.Service.outputs (Y) A (Q) q₂


noncomputable def openingCost : ℝ≥0∞ :=
  Pr{let x ← ((fun z => (Y).scanPedersen z.1.2.2.2) <$> draw)}[
    ∃ c d, x = some (c,d) ∧ c.1 ≠ d.1 ∧
      c.1 • (Y).frame.pg.Y0 + c.2 • (Y).frame.pg.Y1 =
      d.1 • (Y).frame.pg.Y0 + d.2 • (Y).frame.pg.Y1]

noncomputable def dateCost : ℝ≥0∞ :=
  (Y).plugAdv 0 ((fun z => (Y).pluginOut 0 z.1.2.2.2) <$> draw)

theorem reports_eq :
    localLoss (Y) A (Q) q₂ = openingCost e p nd A a q₂ + dateCost e p nd A a q₂ := by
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



theorem terminal (st : A.St) (t : Table) :
    expRuns (BbsShows.read e C A q₂ (st,t)) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have h := continuationCost e p A q₂ (pure (st,t))
  rwa [pure_bind] at h

noncomputable def bound :=
  (3 * space p a : ℝ≥0∞) / Fintype.card Challenge +
  ((q₂+3)*BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
  (risk e p nd A a q₂ + charge e p A a +
    (openingCost e p nd A a q₂ + dateCost e p nd A a q₂))

end DeviceBinding.BbsShows.Mixed
