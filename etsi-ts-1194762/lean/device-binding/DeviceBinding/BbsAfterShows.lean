-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowGame

/-! Both the same-run and no-explanation events use the entitled log, with freshness on bare packets. None of the honest credential rows are added to that log. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
open Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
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


def Explains (z : Original p) :=
  ∃ u m, Pair.ReplayRecord.Explains (Y) J (R) z u m

theorem explains {z : Original p × ExtOut Submitted (BbsDatePm.ScalarProofs V)}
    (ok : Recovered e p nd z) : Explains e p nd z.1 := by
  obtain ⟨_,u,m,_,_,_,_,hit,_⟩ := ok.2
  exact ⟨u,m,hit⟩

theorem separate {z} (hz : z ∈ support (original e p M nd A a notify)) :
    (∃ d ∈ support BbsDraw.exponents, z.1.1 = (issue p M d).toList) ∧
    ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (Y) J z.2.1 m := by
  unfold original Pair.Service.ordinary at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨⟨k,b,st,σ,log⟩,hp,hn⟩ := hz
  erw [mem_support_bind_iff] at hn
  obtain ⟨n,_,ho⟩ := hn
  erw [support_map] at ho
  obtain ⟨r,_,rfl⟩ := ho
  refine ⟨?_,issued (Y) A J real hp⟩
  unfold Pair.Service.start at hp
  erw [mem_support_bind_iff] at hp
  obtain ⟨⟨k',s,t,l⟩,_,hh⟩ := hp
  erw [support_map] at hh
  obtain ⟨⟨h,s',u⟩,hy,eq⟩ := hh
  cases eq
  simp only [enroll,Exposure.service,mem_support_bind_iff] at hy
  obtain ⟨d,hd,hy⟩ := hy
  refine ⟨d,hd,?_⟩
  cases E : issue p M d with
  | none => simp only [E,support_pure,Set.mem_singleton_iff] at hy; cases hy; rfl
  | some y =>
    simp only [E,support_map] at hy
    obtain ⟨u,_,eq⟩ := hy
    exact congrArg (fun z => z.1.1) eq.symm

theorem afterShows (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => (z.1.1,z.1.2.1)) <$> retained e p M nd A a notify q₂ =ᵈ
      original e p M nd A a notify) ∧
    Pr{let z ← retained e p M nd A a notify q₂}[(Y).Accepted Binds z.1.2.1 ∧
      ¬ Recovered e p nd z.1.2] ≤ bound e p M nd A a notify get q₁ q₂ ∧
    Pr{let z ← retained e p M nd A a notify q₂}[Fresh p z.1.1 z.1.2.1 ∧
      (Y).Accepted Binds z.1.2.1 ∧ ¬ Recovered e p nd z.1.2] ≤ bound e p M nd A a notify get q₁ q₂ ∧
    Pr{let z ← original e p M nd A a notify}[Fresh p z.1 z.2 ∧
      (Y).Accepted Binds z.2 ∧ ¬ Explains e p nd z.2] ≤ bound e p M nd A a notify get q₁ q₂ ∧
    (∀ pk, IsQueryBoundP (Pair.Service.Report.send (Y) A sim q₂ pk)
      (fun q => q.isRight = true) s) ∧
    expRuns (retained e p M nd A a notify q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  obtain ⟨law,miss,calls,effort⟩ := afterExposure e p M nd A a notify get q₁ q₂ ready nz s hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law,miss,(prEvent_mono _ _ _ (fun _ z => z.2)).trans miss,?_,calls,effort⟩
  rw [← law.prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans miss
  exact fun _ h => ⟨h.2.1,fun v => h.2.2 (explains e p nd v)⟩

end DeviceBinding.BbsShows
