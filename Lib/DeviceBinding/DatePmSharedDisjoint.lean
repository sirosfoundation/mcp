-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmLiveDisjoint
import DeviceBinding.BbsDatePmPrivacy

/-! # Public data sufficient for exact simulation after a successful draw

Every installed commitment vector replaces the initial placeholders.
In particular the simulator may start with a record zero outside the
one disclosure, even if that artificial record would not be admitted. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)
open AcceptedTranscript.G2 BbsVectorPrivacy
variable (M : Fin 6 → BLSScalar) (d : BindingDigest)
local notation "B" => BbsDatePm.Config.toConfig (bbs p n)

open OracleComp OracleSpec ENNReal
open BbsDatePm.Config (empty)
local notation "S" => single p n M d
local notation "C" => bbs p n
def stripped (m : BLSScalar) : Fin 6 → BLSScalar :=
  fun i => if i = 0 then m else 0
local notation "P" => single p n (stripped (M 0)) d

theorem sameVisible :
    (inputs p M).disclosed = (inputs p (stripped (M 0))).disclosed := by
  funext i
  simp only [HolderInputs.disclosed,inputs,shown,decide_eq_true_eq]
  split
  next h => simp [h,stripped]
  · rfl

theorem sameInstalled (v : Fin 3 → BlsG1) : (S).install v = (P).install v := by
  have eq := sameVisible p M
  unfold single BbsDate.Config.Single.install HolderInputs.statement
  simp only [eq]
  congr 2

variable (direct : Bool) (aux : IssuerSample BlsG1) (ny : BlsG1)

theorem publicInitial :
    (C).simulator S (by decide) direct aux ny empty =
      (C).simulator P (by decide) direct aux ny empty := by
  unfold BbsDatePm.Config.simulator
  congr 1
  funext v
  have clear (s : (B).Single 5) : (C).Clear s empty v := by
    intro i _
    rcases i with t|⟨j,t⟩
    · rfl
    · fin_cases j <;> rfl
  unfold BbsDatePm.Config.guarded
  rw [ite_eq_left (clear S),ite_eq_left (clear P)]
  simp only [BbsDatePm.Config.simPrepared,BbsDate.Config.Single.launchSim,
    sameInstalled p n M d v]

end DeviceBinding.DatePm.Disjoint
