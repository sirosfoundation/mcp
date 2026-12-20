-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapFront

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

open BbsDate.Config.Single (opened)
variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)
local notation "B" => left p n
local notation "P" => DatePm.Ordered.ps p
local notation "S" => template p n M
local notation "W" => DatePm.Ordered.witness p n M a c
local notation "Q" => pluginNonce p n
local notation "R" => recipe p (M 0) (visibleNym p M)
local notation "V" => BbsDate.Config.Single.actual S W

abbrev PairView := BbsDate.Decorated (BbsDate.Packet 6 2 BLSScalar)

theorem realLast (r : Coins) (d : Day) (o : PairView)
    (τ : BbsDate.Config.Single.Table)
    (v : o.1.statement.fields.commitments = actual P M r)
    (hd : (o.1.dateProof,o.2 1) = d) :
    part extract (do
      let m ← (B).sampler (by decide) false
      (B).pmAt ((S).route R (V r)) (opened W r) o m (τ,empty.2))
      (lastReal P M r d) := by
  let X := (S).route R (V r)
  have eq : (B).seedOpen X (opened W r) = seeds P M r := by
    funext j
    fin_cases j <;> rfl
  unfold lastReal
  refine splitDraw _ _ _ _ fun m => ?_
  unfold BbsDatePm.Config.pmAt
  by_cases h : (B).keep m = true
  · have g : (P).keep m = true := h
    rw [ite_eq_left h,roStep_run_fresh _ _ rfl,bind_map_left]
    refine splitDraw _ _ _ _ fun word => ?_
    rw [ite_eq_left g]
    apply report
    right
    change some (some (o.1.statement.fields.commitments,(o.1.dateProof,o.2 1),
      Pseudonym.responseShift (scalarAnswer word) ((B).seedOpen X (opened W r)) m,word)) = _
    rw [eq,v,hd]
  · rw [ite_eq_right h]
    exact erase _ _ _ rfl

theorem realSource :
    part extract (realBbs p n M a c empty) (real P p.cyclic M Q) := by
  unfold realBbs BbsDatePm.Config.rebuilt real
  refine splitDraw _ _ _ _ fun r => ?_
  let X := (S).route R (V r)
  let Y := X.install (V r)
  have v : actual P M r = V r := by funext j; fin_cases j <;> rfl
  unfold BbsDatePm.Config.launchAll BbsDate.Config.Single.launch
  split
  · have law := Y.run_ideal (opened W r) empty.1 (fun _ => rfl) (fun _ => rfl)
    refine replaceSource _ _ _ _ (law.bind_left _) ?_
    simp only [BbsDate.Config.Single.ideal,bind_assoc,pure_bind]
    refine ignoreDraw _ _ _ _ fun b => ?_
    refine ignoreDraw _ _ _ _ fun t => ?_
    have same : PSDate.Privacy.date (B).date (B).pg Y.ds Y.cyclic
        (Y.op (opened W r)) = dayReal P p.cyclic M Q r := by
      unfold dayReal
      rw [v]
      rfl
    rw [same]
    refine splitDraw _ _ _ _ fun d => ?_
    rcases t with ⟨_|ann,_|z⟩
    · exact ignoreDraw _ _ _ _ (fun _ => erase _ _ _ rfl)
    · exact ignoreDraw _ _ _ _ (fun _ => erase _ _ _ rfl)
    · exact ignoreDraw _ _ _ _ (fun _ => erase _ _ _ rfl)
    · exact realLast p n M a c r d (Y.pack ann z b d) _ v.symm rfl
  · rw [pure_bind]
    exact ignoreDraw _ _ _ _ (fun _ => erase _ _ _ rfl)

end DeviceBinding.TripleProfile.Swap
