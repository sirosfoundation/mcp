-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapReal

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

theorem modelLast (o : PairView) (ny : BlsG1) (τ : BbsDate.Config.Single.Table)
    (v : Points) (d : Day) (eq : o.1.statement.fields.commitments = v)
    (hd : (o.1.dateProof,o.2 1) = d) :
    part extract ((B).attach (by decide) false ny empty.2 (some o,τ))
      (lastModel P Q ny v d) := by
  subst v d
  simp only [BbsDatePm.Config.attach,Bool.false_eq_true,ite_false,lastModel,PMDirect.mix]
  refine splitDraw _ _ _ _ fun field => ?_
  split
  · exact erase _ _ _ rfl
  · unfold BbsDatePm.Config.directAttach
    refine splitDraw _ _ _ _ fun word => ?_
    refine splitDraw _ _ _ _ fun m => ?_
    exact report _ _ _ (Or.inr rfl)

theorem fakeSource (shown : BLSScalar) (ny : BlsG1) (aux : IssuerSample BlsG1) :
    part extract (publicBbs p n shown ny aux empty) (model P p.cyclic Q ny) := by
  let T := template p n (DatePm.Ordered.stripped shown)
  unfold publicBbs BbsDatePm.Config.publicRun model
  rw [bind_map_left]
  refine splitDraw _ _ _ _ fun r => ?_
  let v : Points := fun j => r j • p.ped.Y1
  let Y := T.route (recipe p shown ny) v
  let X := Y.install v
  have clear : (B).Clear Y empty v := by
    rintro (t|⟨j,t⟩) _
    · rfl
    · fin_cases j <;> rfl
  change part extract ((B).guarded Y _ false aux ny empty v) _
  rw [BbsDatePm.Config.guarded,ite_eq_left clear]
  unfold BbsDatePm.Config.simPrepared BbsDate.Config.Single.launchSim
  split
  · rw [X.clear_eq empty.1 aux (fun _ _ => rfl)]
    simp only [BbsDate.Config.Single.simulator,bind_assoc,pure_bind]
    refine ignoreDraw _ _ _ _ fun b => ?_
    refine ignoreDraw _ _ _ _ fun t => ?_
    refine splitDraw _ _ _ _ fun d => ?_
    rcases t with ⟨_|ann,_|z⟩
    · exact erase _ _ _ rfl
    · exact erase _ _ _ rfl
    · exact erase _ _ _ rfl
    · exact modelLast p n (X.pack ann z b d) ny _ v d rfl rfl
  · rw [pure_bind]
    exact erase _ _ _ rfl

end DeviceBinding.TripleProfile.Swap
