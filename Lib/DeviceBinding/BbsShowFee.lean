-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowService

/-! The source may be missing, including after an empty or entirely refused prefix. Its charge is paid once for all requests, even if the simulator uses it repeatedly. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
open MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record)
  {S : Type} (a : Steps S) (notify : S → Bool → S) (s : S) (t : Table)
open AnonymousEnrollment

variable (get : S → Option Sample)

noncomputable def mimic (front : Nonce → Published) : ProbComp (S × Table) :=
  match get s with
  | none => pure (s,t)
  | some aux => resumption e a notify s t front aux

def supplies (x : BLSScalar) : Prop := ∃ aux, get s = some aux ∧ aux.Valid x

open Classical in
noncomputable def fee (x : BLSScalar) (n : ℕ) : ℝ≥0∞ :=
  if supplies s get x then cost a n else 1

theorem absent (x : BLSScalar) (n : ℕ) (noneFound : get s = none) :
    fee a s get x n = 1 := by simp [fee,supplies,noneFound]

theorem usingReply (n : ℕ) (k : Record) (v : BlsG1) (c : BLSScalar)
    (ok : SigEq p.gen p.domain p.x k v c)
    (saved : get s = fromReply p.gen p.domain k (some (v,c))) :
    fee a s get p.x n = cost a n := by
  obtain ⟨aux,eq,h⟩ := sample_of_success _ _ _ _ _ _ ok
  exact ite_eq_left (show supplies s get p.x from ⟨aux,saved.trans eq,h⟩)

theorem conditional (ready : (DatePm.Ordered.ps p).Ready M) (nz : Bm p.gen p.domain M ≠ 0)
    (n : ℕ) (small : CacheSize t n) :
    Session.tv (Prod.snd <$> enroll e p M a notify s t)
      (mimic e a notify s t get (fun i => published p i (M 0) (visibleNym p M))) ≤
      fee a s get p.x n := by
  unfold fee
  split
  · rename_i h
    obtain ⟨aux,saved,valid⟩ := h
    rw [mimic,saved]
    exact comparison e p M a notify s t ready nz aux valid n small
  · let : MeasurableSpace (S × Table) := ⊤
    exact measureETVDist_le_one _ _

end DeviceBinding.BbsShows
