-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiLive
import DeviceBinding.PSShowReports

/-! Specialize the existing PS report separation to this actual mixed prefix. There is one message-binding event, one DATE alternative and no pseudonym exception. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N] {n : ℕ}
    (A : Adv GT N) (q₂ : ℕ)
variable (a : Schedule GT (DatePm.Ordered.ps p) n A.St)
local notation "K" => PS.publicKey p.bp₂
local notation "Q" => Multi.start e base p A a
local notation "trial" => Pair.Service.outputs (U) A (Q) q₂

noncomputable def openingCost : ℝ≥0∞ :=
  Pr{let x ← ((fun z => (U).scanPedersen z.1.2.2.2) <$> trial)}[
    ∃ c d, x = some (c,d) ∧ c.1 ≠ d.1 ∧
      c.1 • (U).frame.pg.Y0 + c.2 • (U).frame.pg.Y1 =
      d.1 • (U).frame.pg.Y0 + d.2 • (U).frame.pg.Y1]

noncomputable def dateCost : ℝ≥0∞ :=
  (U).plugAdv 0 ((fun z => (U).pluginOut 0 z.1.2.2.2) <$> trial)

theorem reports_eq :
    Pair.Service.localLoss U A Q q₂ = openingCost e base p A q₂ a + dateCost e base p A q₂ a := by
  have inj : Function.Injective (fun c : BLSScalar => c • (U).frame.pg.Y1) := p.cyclic.1
  have nz : (U).frame.pg.Y1 ≠ 0 := by
    intro h
    have eq : (1 : BLSScalar) = 0 := inj (by simp [h])
    exact one_ne_zero eq
  have empty : (U).plugAdv 1 ((fun z => (U).pluginOut 1 z.1.2.2.2) <$> trial) = 0 := by
    unfold Pair.plugAdv
    rw [prEvent_eq_zero_iff]
    rintro _ _ ⟨_,bad,_⟩
    exact Empty.elim bad
  unfold Pair.Service.localLoss
  rw [Pair.pedAdv_eq_messageBinding _ nz,Fin.sum_univ_two,empty,add_zero]
  rfl

end DeviceBinding.HonestShows.Multi
