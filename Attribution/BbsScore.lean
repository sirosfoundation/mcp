-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsSampled

/-! The averaged provider term is a single sampled-key score for the same
public program. The challenger samples once and evaluates the test using
its own key, returned report and actual successful issuance log. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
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


def reportTest (z : Key p × ExtOut Submitted (BbsDatePm.ScalarProofs ((registered p).ports e)) ×
    List Record) : Prop := Report.event (Y) z.1 z.2.2 z.2.1

section
variable (k : Key p)
noncomputable def playAt :=
  let v := install p k
  reportTrial e v nd W cap q

local notation "Reg" => registered (install p k)
local notation "keyAt" => (pure (Parameters.signingKey (install p k) (DateComparison.Six.nonce 0)) : ProbComp (ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig Reg))))
local notation "dummyAt" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig Reg))) (_ : Record) =>
    (none : Option (BlsG1 × BLSScalar)))
local notation "VAt" => BbsDatePm.Config.ports Reg e
local notation "coreAt" => BbsDatePm.Config.bbs Reg e keyAt id dummyAt nd
local notation "XAt" => BbsDatePm.socket VAt (BbsDatePm.Config.check Reg) (BbsDate.Config.pg (BbsDatePm.Config.toConfig Reg)) coreAt (BbsDatePm.Config.plugins Reg e)
local notation "JAt" => BbsDraw.signer XAt

theorem one_public_trial :
    playAt e p nd W cap q k = Pair.onlineTrial JAt (fun _ => Pub k.publicKey) := rfl
end

variable (d : ProbComp (Key p))
noncomputable def providerScore : ℝ≥0∞ :=
  Pr{let z ← IssuerDraw.observed d (playAt e p nd W cap q)}[
    reportTest e (install p z.1) nd z.2]

theorem provider_average :
    providerScore e p nd W cap q d = Trial.average d
      (fun k => scoredClient e (install p k) nd W cap q) :=
  IssuerDraw.scored d (playAt e p nd W cap q) (fun k => reportTest e (install p k) nd)

theorem sampledCost_eq :
    sampledCost e p nd W cap q d =
      fixedAllowance cap q +
      (providerScore e p nd W cap q d +
        Trial.average d (fun k => before e (install p k) (sched_ (install p k))) +
        (Trial.average d (fun k => openingCost e (install p k) nd (A_ (install p k))
          (sched_ (install p k)) q) +
         Trial.average d (fun k => dateCost e (install p k) nd (A_ (install p k))
          (sched_ (install p k)) q))) +
      (3 + 2 * cap.corruptions : ℝ≥0∞) / blsOrder := by
  unfold sampledCost keyTerms
  simp only [correction,Trial.average_add,provider_average]

end DeviceBinding.BbsShows.Mixed
