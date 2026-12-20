-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateSelectedSix
import DeviceBinding.BbsShowFee
import DeviceBinding.BbsShowReduction

/-! A single fixed registration, fresh exponents on every signing call and a separate independent holder. The deterministic-signature field is unused by BbsDraw.signer. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open DateComparison.Six (Challenge packed packed_injective)
open Pair.Service

noncomputable def registered (p : Parameters) := left p (DateComparison.Six.nonce 0)
abbrev Adv (p : Parameters) := UnfAdv Addr FieldWord BLSScalar BlsG1 BLSScalar Challenge
    Submitted (ConfiguredBbsPublicKey (registered p).setup) 6

def encode (n : Challenge) := (packed n).val

abbrev Journal (S : Type) := Exposure.History Entry S Addr FieldWord Nonce Submitted
abbrev Original (p : Parameters) := ConfiguredBbsSigningKey (registered p).setup × List Record ×
    Challenge × Submitted × (Fin 3 → FieldWord)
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

noncomputable def original : ProbComp (Journal A.St × Original p) :=
  Pair.Service.ordinary (I := Bbs.scheme (X)) A (Q) (Stg)

noncomputable def retained := Pair.Service.keep (Y) A (Q) q₂
noncomputable def bound :=
  (C).afterCost e keys id dummy nd A q₂ real sim payment (q₁ + Exposure.reads a + 3*a.length)

def Fresh {S : Type} (h : Journal S) (z : Original p) :=
  Exposure.Fresh Prod.fst (DateComparison.Six.nonce z.2.2.1) z.2.2.2.1.1 h.2

def Recovered (z : Original p × ExtOut Submitted (BbsDatePm.ScalarProofs V)) :=
  (C).Recovered e keys id dummy nd encode z ∧
  Pair.ReplayRecord.Recovered (Y) J (R) z

theorem afterExposure (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => (z.1.1,z.1.2.1)) <$> retained e p M nd A a notify q₂ =ᵈ
      original e p M nd A a notify) ∧
    Pr{let z ← retained e p M nd A a notify q₂}[(Y).Accepted Binds z.1.2.1 ∧
      ¬ Recovered e p nd z.1.2] ≤ bound e p M nd A a notify get q₁ q₂ ∧
    (∀ pk, IsQueryBoundP (Pair.Service.Report.send (Y) A sim q₂ pk)
      (fun q => q.isRight = true) s) ∧
    expRuns (retained e p M nd A a notify q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  refine (C).afterExposure e keys id dummy nd encode A q₁ q₂ real sim payment s hs
    packed_injective (fun pk => (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
    (fun _ _ h => h) _ ?_ ?_
  · intro _ st t sz r hr
    exact (size e p M a notify st t ready nz q₁ sz hr).2.1
  · intro z _ sz
    exact conditional e p M a notify _ _ get ready nz q₁ sz

end DeviceBinding.BbsShows
