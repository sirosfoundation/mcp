-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.Draw
import Attribution.BbsRegistration

/-! The public reduction runs with the actual public key supplied by the
challenger. Its score uses the successful log, which is private to the game.
The single auxiliary sample is obtained inside the charged signing budget. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open AcceptedTranscript.G9.Sampled

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (nd : ∀ y, e y p.bp₂ = 0 → y = 0)
  {n : ℕ} (W : ∀ i : Installation, i.Strategy n) (cap : Port.Caps) (q : ℕ)

local notation "Pub" => Installation.sampledProgram e W cap q (data p) (scope p)
local notation "SK" => Key p
local notation "A_" v:arg => Installation.Strategy.prover (W (data v))
local notation "sched_" v:arg => Installation.Strategy.schedule (W (data v)) cap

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

theorem program_at (k : SK) :
    Installation.client e W cap q (data (install p k)) = Pub k.publicKey :=
  rfl

noncomputable def reportTrial :=
  Pair.onlineTrial J (fun _ => Installation.client e W cap q (data p))

noncomputable def scoredClient :=
  Pr{let z ← reportTrial e p nd W cap q}[Report.event (Y) z.1 z.2.2 z.2.1]

theorem same_score :
    risk e p nd (A_ p) (sched_ p) q = scoredClient e p nd W cap q := rfl

def passes := Pair.Accepted (Y) (BbsDatePm.Config.binds C e encode)
def recorded (z : Audit n × Original p) : Prop :=
  z.2.2.1 = MultiUser.entitled z.1.2 ∧
  MultiUser.Proven (sign p) z.1.2 ∧
  ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (Y) J z.2.1 m

noncomputable def fixedAllowance :=
  (3 * (cap.reads + 3 * cap.shows : ℕ) : ℝ≥0∞) / Fintype.card Challenge +
  ((q+3)*BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

noncomputable def keyTerms (k : SK) : ℝ≥0∞ :=
  scoredClient e (install p k) nd W cap q + before e (install p k) (sched_ (install p k)) +
    (openingCost e (install p k) nd (A_ (install p k)) (sched_ (install p k)) q +
      dateCost e (install p k) nd (A_ (install p k)) (sched_ (install p k)) q)

noncomputable def correction :=
  (3 + 2 * cap.corruptions : ℝ≥0∞) / blsOrder

noncomputable def sampledCost (d : ProbComp SK) :=
  fixedAllowance cap q + Trial.average d (keyTerms e p nd W cap q) + correction cap

theorem price_at (k : SK) :
    bound e (install p k) nd (A_ (install p k)) (sched_ (install p k)) q =
      fixedAllowance cap q + keyTerms e p nd W cap q k + correction cap := by
  unfold bound
  erw [price e (install p k) (A_ (install p k)) (sched_ (install p k)),same_score e (install p k) nd W cap q]
  unfold keyTerms
  change fixedAllowance cap q + (_ + (_ + correction cap) + _) = _
  ac_rfl

theorem average_price (d : ProbComp SK) :
    Trial.average d (fun k => bound e (install p k) nd (A_ (install p k)) (sched_ (install p k)) q) ≤
      sampledCost e p nd W cap q d := by
  simp only [price_at e p nd W cap q,Trial.average_add]
  exact add_le_add (add_le_add (IssuerDraw.average_const_le _ _) le_rfl)
    (IssuerDraw.average_const_le _ _)

end DeviceBinding.BbsShows.Mixed
