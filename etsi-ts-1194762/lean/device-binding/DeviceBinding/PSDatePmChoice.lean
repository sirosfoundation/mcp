-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmAdaptive
import DeviceBinding.PSDatePmDirectPrior

/-! # Public selection of a PS presentation sampler

A fixed public rule may use the original draw on one request and the
nonidentity draw on the next. Choosing different rules on the two
sides of a comparison is not permitted. A different abort law could
itself disclose which credential was used. -/

namespace DeviceBinding.PSDatePm.Repeated.Selection
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory
open Config Session
open PSDate (Holder)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {S A Msg GT : Type}

local notation "Cache₃" => Table GT L N D
local notation "Addr" => Address GT L N D
local notation "Query" => Request L N D k Msg
local notation "Y" => Option (View GT L N D k Msg)
local notation "Steps" => List (Step S Cache₃ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₃ Query Y

variable [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : BlsG1) (w u : Holder L Msg)

variable (h : 1 ≤ k) (direct : Request L N D k Msg → Bool)

noncomputable def real : Kernel Query Cache₃ Y :=
  fun r t => if direct r then
    r.cfg.direct e w r.data.two.nonce r.data.two.digest r.cyclic h t
  else Repeated.real e w r t

noncomputable def publicSim : Kernel Query Cache₃ Y :=
  fun r t => if direct r then
    r.cfg.directAfter e r.cyclic base h t r.data
  else Repeated.publicSim e base r t

theorem single_sim (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (t : Cache₃) (ok : Eligible e w r) :
    tv (real e w h direct r t) (publicSim e base h direct r t) ≤ price r t := by
  unfold real publicSim
  split
  · refine le_iInf fun p => le_iInf fun hp => ?_
    have H := r.cfg.direct_prior e w r.data.two.nonce r.data.two.digest r.cyclic base h t gen ok.1 hp
    rw [ok.2] at H
    exact H
  · exact Repeated.single_sim e base w gen r t ok

include base in
theorem single_two (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (t : Cache₃) (ok : Eligible e w r) (ok' : Eligible e u r) :
    tv (real e w h direct r t) (real e u h direct r t) ≤ price r t := by
  unfold real
  split
  · refine le_iInf fun p => le_iInf fun hp => ?_
    exact r.cfg.direct_two e w r.data.two.nonce r.data.two.digest r.cyclic base h t gen u
      ok.1 ok'.1 (ok.2.trans ok'.2.symm) hp
  · exact Repeated.single_two e base w u gen r t ok ok'

theorem real_growth (r : Query) (ok : Eligible e w r) (t : Cache₃) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (real e w h direct r t), CacheSize z.2 (n+3) := by
  unfold real
  split
  · exact fun _ hz =>
      (r.cfg.direct_ok e w r.data.two.nonce r.data.two.digest r.cyclic h t ok.1 hz).2.1 n ht
  · exact Repeated.real_growth e w r ok t n ht

theorem sim_growth (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (ok : Eligible e w r) (t : Cache₃) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (publicSim e base h direct r t), CacheSize z.2 (n+3) := by
  unfold publicSim
  split
  · intro z hz
    have mem : z ∈ support (r.cfg.directAfter e r.cyclic base h t
        (r.cfg.visible w r.data.two.nonce r.data.two.digest)) := by rw [ok.2]; exact hz
    exact (r.cfg.directSim_ok e w r.data.two.nonce r.data.two.digest r.cyclic base h t gen ok.1 mem).2.1 n ht
  · exact Repeated.sim_growth e base w gen r ok t n ht

theorem adaptivePrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (publicSim e base h direct) (fun r _ => Eligible e w r) steps s t) :
    tv (run (real e w h direct) steps s t) (run (publicSim e base h direct) steps s t) ≤
      expected (publicSim e base h direct) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (single_sim e base w h direct gen) steps s t good)

include base in
theorem adaptiveTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real e u h direct) (fun r _ => Eligible e w r ∧ Eligible e u r) steps s t) :
    tv (run (real e w h direct) steps s t) (run (real e u h direct) steps s t) ≤
      expected (real e u h direct) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (fun r t a => single_two e base w u h direct gen r t a.1 a.2) steps s t good)

include base in
theorem adaptiveObservation (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real e u h direct) (fun r _ => Eligible e w r ∧ Eligible e u r) steps s t)
    (observe : Log → ProbComp A) :
    tv (run (real e w h direct) steps s t >>= observe) (run (real e u h direct) steps s t >>= observe) ≤
      expected (real e u h direct) price steps s t :=
  (postprocess _ _ observe).trans (adaptiveTwo e base w u h direct gen steps s t good)

theorem oraclePrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (publicSim e base h direct) (fun r _ => Eligible e w r) (rounds.map Round.step) s t) :
    tv (run (real e w h direct) (rounds.map Round.step) s t)
      (run (publicSim e base h direct) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real e w h direct) (publicSim e base h direct) (Eligible e w)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok u m hu => (single_sim e base w h direct gen r u ok).trans (price_size r u m hu))
    (sim_growth e base w h direct gen) rounds s t n ht good).trans (schedule_le rounds n q cap)

include base in
theorem oracleTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (real e u h direct) (fun r _ => Eligible e w r ∧ Eligible e u r)
      (rounds.map Round.step) s t) :
    tv (run (real e w h direct) (rounds.map Round.step) s t)
      (run (real e u h direct) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real e w h direct) (real e u h direct) (fun r => Eligible e w r ∧ Eligible e u r)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok t m hsize => (single_two e base w u h direct gen r t ok.1 ok.2).trans (price_size r t m hsize))
    (fun r ok => real_growth e u h direct r ok.2) rounds s t n ht good).trans (schedule_le rounds n q cap)

theorem freshPrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (publicSim e base h direct) (fun r u => Eligible e w r ∧ Fresh r u) steps s t) :
    run (real e w h direct) steps s t =ᵈ run (publicSim e base h direct) steps s t :=
  fresh_eq _ _ _ (single_sim e base w h direct gen) steps s t path

include base in
theorem freshTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (real e u h direct) (fun r v => (Eligible e w r ∧ Eligible e u r) ∧ Fresh r v) steps s t) :
    run (real e w h direct) steps s t =ᵈ run (real e u h direct) steps s t :=
  fresh_eq _ _ _ (fun r t a => single_two e base w u h direct gen r t a.1 a.2) steps s t path

end DeviceBinding.PSDatePm.Repeated.Selection
