-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.SharpVecAuditSimulation
import DeviceBinding.SharpVecCommonRate
import DeviceBinding.SharpPrivacyCharge

/-! The exact cost of the public cap for a single show after two signing
attempts. A visible timeout is possible only when both signatures were
issued. It is disjoint from a genuine wallet stop, even at cap zero. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common.Capped
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential.Session
open SharpDate.Privacy.Supplied (timeoutFee)
open SharpDate.Privacy.Exact (Charge)
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type}

def timedOut (z : Shown L N D Raw) : Prop := ∃ n, z.2 = some (n,none)

theorem no_timeout (P : ProbComp (View L N D Raw)) :
    Pr{let z ← embed <$> P}[timedOut z] = 0 := by
  rw [prEvent_map,prEvent_eq_zero_iff]
  rintro ⟨e,(_|⟨n,y⟩)⟩ _ <;> simp [timedOut,embed]

variable (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D)
    [DecidableEq (Address L N D)] (book : Finset FieldWord) (t : ℕ)

local notation "Sim" => pair p hash cyclic x policy i j nonce initial book t
local notation "Run" => issued p hash cyclic x policy i j nonce initial book t
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "ε" => timeoutFee book.card t

theorem refusal_rate (e f : BLSScalar) (miss : I e = none ∨ J f = none) :
    Pr{let z ← Sim e f}[timedOut z] = 0 := by
  rw [no_show p hash cyclic x policy i j nonce initial book t e f miss]
  simp [timedOut]

variable (setup : Setup p x) (left : Cleared p policy i)
    (cover : Privacy.Covers initial book)
include setup left cover

theorem pair_rate (e f : BLSScalar) {a b : Entry L Raw}
    (hi : I e = some a) (hj : J f = some b) :
    Pr{let z ← Sim e f}[timedOut z] = ε := by
  obtain ⟨ea,ra⟩ := ready_of_issue p x policy i.raw i.point i.scalar setup left e hi
  have shown : Privacy.revealed p (signedRow i a) = Privacy.Single.seen p policy i.raw := by
    change a.input.2 ∘ p.layout.rev = _
    rw [ea]
    rfl
  have law (n : PluginNonce) :
      Pr{let y ← Privacy.limited p n hash cyclic initial book (Privacy.Single.seen p policy i.raw) t}[y = none] = ε := by
    rw [← shown]
    exact ((Privacy.cost p n hash cyclic initial book (signedRow i a) x ra cover).2.2 t).1
  have answers : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,hi,hj]
  rw [pair,publishSim,answers,prEvent_map]
  simp only [enabled,Option.isSome_some,Bool.and_self,after,ite_true,prEvent_bind_eq_tsum,
    prEvent_map,timedOut,Option.some.injEq,Prod.mk.injEq,exists_eq_left',law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (right : Cleared p policy j)
include right

theorem rate : Pr{let z ← Run}[timedOut z] = (1 - fee)^2 * ε := by
  rw [issued_law,pow_two,mul_assoc]
  refine after_signing p x policy i setup left _ _ _ ?_ ?_
  · intro e a ha
    refine after_signing p x policy j setup right _ _ _ ?_ ?_
    · intro f b hb
      exact pair_rate p hash cyclic x policy i j nonce initial book t setup left cover e f ha hb
    · intro f hf
      exact refusal_rate p hash cyclic x policy i j nonce initial book t e f (.inr hf)
  · intro e he
    rw [prEvent_bind_eq_tsum]
    simp only [fun f => refusal_rate p hash cyclic x policy i j nonce initial book t e f (.inl he),
      mul_zero,tsum_zero]

variable (side : Bool) (matched : Matched p policy i j)
include matched
local notation "Actual" => real p hash cyclic x policy i j nonce initial side

theorem charge : Charge timedOut Run (embed <$> Actual) := by
  rw [issued_law,real_law,map_bind]
  refine Charge.bind _ _ _ fun e => ?_
  rw [map_bind]
  refine Charge.bind _ _ _ fun f => ?_
  refine ⟨?_,no_timeout _⟩
  by_cases miss : I e = none ∨ J f = none
  · rw [no_show p hash cyclic x policy i j nonce initial book t e f miss,
        refusal p hash cyclic x policy i j nonce initial side e f miss,map_pure]
    exact (same _).trans_le zero_le
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (not_or.mp miss).1
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (not_or.mp miss).2
  let : MeasurableSpace (Shown L N D Raw) := ⊤
  rw [pair_rate p hash cyclic x policy i j nonce initial book t setup left cover e f ha hb,
    tv,measureETVDist_comm]
  exact pair_bound p hash cyclic x policy i j nonce initial book t side
    setup left right matched cover e f

theorem fixed_exact : tv (embed <$> Actual) Run = (1 - fee)^2 * ε := by
  let : MeasurableSpace (Shown L N D Raw) := ⊤
  rw [tv,measureETVDist_comm]
  exact (charge p hash cyclic x policy i j nonce initial book t setup left cover right side
    matched).exact_tv.trans (rate p hash cyclic x policy i j nonce initial book t setup left cover right)

theorem audit_exact :
    tv (Privacy.Audit.record <$> auditReal p hash cyclic x policy i j nonce initial side)
      (Run >>= Privacy.Audit.append hash) = (1 - fee)^2 * ε :=
  (Privacy.Audit.capped_distance p hash cyclic x policy i j nonce initial side
    setup left right _).trans
    (fixed_exact p hash cyclic x policy i j nonce initial book t setup left cover right side matched)

end DeviceBinding.SharpVec.Honest.Online.Common.Capped
