-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateSourceParts

/-! # Keep issuer refusal and verifier replay in the source experiment -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192


open Session.Replacement AnonymousEnrollment
variable (p : Parameters) (M : Record) (i : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (aux : IssuerSample BlsG1)
local notation "B" => bb p i
local notation "F" => BbsDate.setting (BbsDate.Config.ports B e) (BbsDate.Config.check B)
local notation "emptyB" => (fun _ : BbsDate.Addresses => (none : Option FieldWord))

theorem saveReport (attempt : ProbComp Attempt) (whole : ProbComp Atom)
    (h : part packet attempt whole) :
    part project ((fun z => some (i,z)) <$> recorded F attempt) whole := by
  intro t
  refine le_trans ?_ (h t)
  rw [prEvent_map]
  let test := fun z : Attempt => ∃ a, packet z = some a ∧ t a
  have law : (Prod.fst <$> recorded F attempt) =ᵈ attempt := by
    unfold recorded
    simp only [map_bind,map_pure]
    refine EvalDistEq.trans (EvalDistEq.bind_right attempt (fun z =>
      EvalDistEq.bind_const (replay F z) (pure z))) ?_
    rw [bind_pure]
  let : MeasurableSpace Attempt := ⊤
  have eq := prEvent_eq_evalDist_of_discrete (Prod.fst <$> recorded F attempt) test
  rw [prEvent_map,law.evalDist_eq,← prEvent_eq_evalDist_of_discrete] at eq
  exact eq.le

theorem realProjection :
    part project (bView p M (pure i) e emptyB) (source p M i) := by
  unfold bView bAttempt BbsDraw.issue
  rw [map_bind]
  refine ignoreDraw _ _ _ _ fun c => ?_
  cases checkedBbsSign p.gen p.domain p.x c M with
  | none => exact erase _ _ _ rfl
  | some z =>
    obtain ⟨a,y⟩ := z
    simp only [map_bind,map_pure,bAfter,pure_bind]
    have H := saveReport p i e _ _ (uncensored p M i a y)
    rw [bind_map_left]
    rw [map_eq_bind_pure_comp] at H
    exact H

theorem modelProjection :
    part project (bSim (pure i) e emptyB aux (bPublic p (M 0))) (surrogate p i) := by
  unfold bSim BbsDraw.model
  refine ignoreDraw _ _ _ _ fun stop => ?_
  split
  · exact erase _ _ _ rfl
  · have H := saveReport p i e _ _ (uncensoredSim p M i aux)
    rw [bStrip p M emptyB aux i] at H
    simp only [bAfterSim,pure_bind,Functor.map_map]
    exact H

end DeviceBinding.DateComparison.Six.Transfer
