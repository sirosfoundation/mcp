-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixPort
import Socket.Credential.MultiMixture

/-! The simulation of an enrollment decision is public. Releasing an unrevealed successful credential costs a refusal probability once. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)

noncomputable def coin (m : Record) (d : Fin blsOrder) := response p m d.val
noncomputable def refuse (_ : Record) := BbsDraw.flag 1 <$> BbsDraw.exponents
noncomputable def grant := MultiUser.accepted refuse

theorem flag (m : Record) (hm : good p m) :
    ((fun d => (coin p m d).isNone) <$> ($ᵗ (Fin blsOrder))) =ᵈ refuse m := by
  have E := publicRefusal p m hm.2
  have h : (fun d => (issue p m d).isNone) = (fun d => (response p m d).isNone) := by
    funext d; change (Prod.mk m <$> response p m d).isNone = _
    cases response p m d <;> rfl
  rw [h,BbsDraw.exponents,Functor.map_map] at E
  exact E

noncomputable local instance : Inhabited (BlsG1 × BLSScalar) := ⟨(0,0)⟩

theorem splitLaw (m : Record) (h : DatePm.Example.policyOK m ∧ good p m) :
    sign p m =ᵈ Tree.mixture (fun z => pending (coin p z)) grant m := by
  rw [sign,BbsDraw.exponents,Functor.map_map]
  exact mixture_law (coin p) grant m ((flag p m h.2).trans (flagLaw refuse m))

theorem refusal (m : Record) (h : DatePm.Example.policyOK m ∧ good p m) :
    Pr{let b ← grant m}[b = false] ≤ 2 / (blsOrder : ℝ≥0∞) := by
  rw [grant,rejected, ← (flag p m h.2).prEvent_eq (fun b => b = true),prEvent_map]
  have E := BbsDraw.refused p.gen p.domain p.x m p.x_ne h.2.2
  rw [BbsDraw.exponents, prEvent_map] at E
  simp only [Option.isNone_iff_eq_none]
  exact E.le

end DeviceBinding.BbsShows.Mixed
