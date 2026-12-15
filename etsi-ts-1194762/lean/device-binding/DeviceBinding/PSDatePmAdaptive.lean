-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmState
import Socket.Credential.SessionOracle

/-! # Adaptive public observations of PS with DATE and a polynomial pseudonym

A public request may change the disclosure and commitment maps,
the DATE predicate, pseudonym scope, nonce and digest. The message width and the
numbers of disclosed positions, commitments and coefficients are fixed. Each side
keeps one credential. It must remain valid and match the public
request on the indicated paths, including the revealed values and the pseudonym.

The public simulator never takes a credential or a signing secret.
Only cells in scope for the chosen request enter the sharper bound.
The direct comparison between two holders uses the same allowance. -/

namespace DeviceBinding.PSDatePm.Repeated

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory
open Config Session
open PSDate (Holder)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {S A Msg GT : Type}

structure Request (L N D k : ℕ) (Msg : Type) where
  cfg : Config L N D k Msg
  data : Public L D Msg
  cyclic : Function.Bijective (fun r : BLSScalar => r • cfg.pg.Y1)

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

def Eligible (r : Query) : Prop :=
  r.cfg.Valid e w ∧ r.cfg.visible w r.data.two.nonce r.data.two.digest = r.data

noncomputable def real : Kernel Query Cache₃ Y :=
  fun r t => r.cfg.threeRead e w r.data.two.nonce r.data.two.digest r.cyclic t

noncomputable def publicSim : Kernel Query Cache₃ Y :=
  fun r t => r.cfg.simulateAfter e r.cyclic base t r.data

/-- Infimum over finite covers of the occupied cells for this public
request. The loss is top if no finite cover exists. -/
noncomputable def price (r : Query) (t : Cache₃) : ℝ≥0∞ :=
  ⨅ p : Finset Addr, ⨅ _ : r.cfg.Covers t r.data.two.nonce r.data.two.digest p,
    (p.card : ℝ≥0∞) / blsOrder

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem price_le (r : Query) (t : Cache₃) {p : Finset Addr}
    (h : r.cfg.Covers t r.data.two.nonce r.data.two.digest p) :
    price r t ≤ (p.card : ℝ≥0∞) / blsOrder :=
  iInf_le_of_le p (iInf_le_of_le h le_rfl)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem price_size (r : Query) (t : Cache₃) (n : ℕ) (ht : CacheSize t n) :
    price r t ≤ (n : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  obtain ⟨l,len,covered⟩ := ht
  have cov : r.cfg.Covers t r.data.two.nonce r.data.two.digest l.toFinset :=
    fun x _ hx => List.mem_toFinset.mpr (covered x hx)
  refine (price_le r t cov).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul' (by exact_mod_cast (List.toFinset_card_le l).trans len) le_rfl

theorem single_sim (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (t : Cache₃) (ok : Eligible e w r) :
    tv (real e w r t) (publicSim e base r t) ≤ price r t := by
  unfold real publicSim price
  refine le_iInf fun p => le_iInf fun hp => ?_
  have h := r.cfg.prior_privacy e w r.data.two.nonce r.data.two.digest r.cyclic base t gen ok.1 hp
  rw [ok.2] at h
  exact h

include base in
theorem single_two (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (t : Cache₃) (ok : Eligible e w r) (ok' : Eligible e u r) :
    tv (real e w r t) (real e u r t) ≤ price r t := by
  have agreement := ok.2.trans ok'.2.symm
  have key := congrArg PSDate.Config.Public.key (congrArg Public.two agreement)
  have shown := congrArg PSDate.Config.Public.shown (congrArg Public.two agreement)
  refine le_iInf fun p => le_iInf fun hp => ?_
  exact r.cfg.prior_twoCredentials e w r.data.two.nonce r.data.two.digest r.cyclic base t gen u
    ok.1 ok'.1 key (congrFun shown) (congrArg Public.nym agreement) hp

theorem adaptivePrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (publicSim e base) (fun r _ => Eligible e w r) steps s t) :
    tv (run (real e w) steps s t) (run (publicSim e base) steps s t) ≤
      expected (publicSim e base) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (single_sim e base w gen) steps s t good)

include base in
theorem adaptiveTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real e u) (fun r _ => Eligible e w r ∧ Eligible e u r) steps s t) :
    tv (run (real e w) steps s t) (run (real e u) steps s t) ≤
      expected (real e u) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (fun r t h => single_two e base w u gen r t h.1 h.2) steps s t good)

include base in
theorem adaptiveObservation (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real e u) (fun r _ => Eligible e w r ∧ Eligible e u r) steps s t)
    (observe : Log → ProbComp A) :
    tv (run (real e w) steps s t >>= observe) (run (real e u) steps s t >>= observe) ≤
      expected (real e u) price steps s t :=
  (postprocess _ _ observe).trans (adaptiveTwo e base w u gen steps s t good)

theorem real_growth (r : Query) (ok : Eligible e w r) (t : Cache₃) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (real e w r t), CacheSize z.2 (n+3) :=
  fun _ hz => (r.cfg.after_ok e w r.data.two.nonce r.data.two.digest r.cyclic t ok.1 hz).2.1 n ht

theorem sim_growth (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r : Query) (ok : Eligible e w r) (t : Cache₃) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (publicSim e base r t), CacheSize z.2 (n+3) := by
  intro z hz
  have mem : z ∈ support (r.cfg.simulateAfter e r.cyclic base t
      (r.cfg.visible w r.data.two.nonce r.data.two.digest)) := by rw [ok.2]; exact hz
  exact (r.cfg.sim_ok e w r.data.two.nonce r.data.two.digest r.cyclic base t gen ok.1 mem).2.1 n ht


/-- k presentations and at most q observer queries before each.
With an empty table and no observer queries the numerator reduces
to 3·k(k−1)/2. Distinct request scopes admit a sharper exact law. -/
noncomputable def allowance (k n q : ℕ) : ℝ≥0∞ :=
  ((k * (n+q) + (3+q) * k.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem schedule_le (rounds : Rounds) (n q : ℕ) (cap : ∀ a ∈ rounds, a.queries ≤ q) :
    schedule (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3 rounds n ≤
      allowance rounds.length n q := by
  simpa only [allowance,div_eq_mul_inv,zero_add,mul_zero] using
    affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 3 rounds n q cap

theorem oraclePrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (publicSim e base) (fun r _ => Eligible e w r) (rounds.map Round.step) s t) :
    tv (run (real e w) (rounds.map Round.step) s t)
      (run (publicSim e base) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real e w) (publicSim e base) (Eligible e w)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok u m hu => (single_sim e base w gen r u ok).trans (price_size r u m hu))
    (sim_growth e base w gen) rounds s t n ht good).trans (schedule_le rounds n q cap)

include base in
theorem oracleTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (real e u) (fun r _ => Eligible e w r ∧ Eligible e u r)
      (rounds.map Round.step) s t) :
    tv (run (real e w) (rounds.map Round.step) s t)
      (run (real e u) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real e w) (real e u) (fun r => Eligible e w r ∧ Eligible e u r)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok t m h => (single_two e base w u gen r t ok.1 ok.2).trans (price_size r t m h))
    (fun r ok => real_growth e u r ok.2) rounds s t n ht good).trans (schedule_le rounds n q cap)

def Fresh (r : Query) (t : Cache₃) :=
  ∀ x, r.cfg.InScope r.data.two.nonce r.data.two.digest x → t x = none

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem free (r : Query) (t : Cache₃) (h : Fresh r t) : price r t ≤ 0 := by
  refine (price_le r t (p := ∅) ?_).trans ?_
  · intro j sc hit
    rw [h _ sc] at hit
    cases hit
  · simp

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem fresh_eq (left right : Kernel Query Cache₃ Y) (ok : Query → Prop)
    (localBound : ∀ r t, ok r → tv (left r t) (right r t) ≤ price r t)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath right (fun r u => ok r ∧ Fresh r u) steps s t) :
    run left steps s t =ᵈ run right steps s t := by
  refine eq_of_zero (bounded left right (fun r u ε => ok r ∧ Fresh r u ∧ ε = 0)
    ?_ _ s t 0 ?_)
  · rintro r u _ ⟨good,h,rfl⟩
    exact (localBound r u good).trans (free r u h)
  induction steps generalizing s t with
  | nil => trivial
  | cons a rest ih =>
    intro i hi
    obtain ⟨⟨good,h⟩,later⟩ := path i hi
    exact ⟨0,0,⟨good,h,rfl⟩,by simp,fun z hz => ih _ _ (later z hz)⟩

theorem freshPrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (publicSim e base) (fun r u => Eligible e w r ∧ Fresh r u) steps s t) :
    run (real e w) steps s t =ᵈ run (publicSim e base) steps s t :=
  fresh_eq _ _ _ (single_sim e base w gen) steps s t path

include base in
theorem freshTwo (gen : Function.Surjective fun a : BLSScalar => a • base)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (real e u) (fun r v => (Eligible e w r ∧ Eligible e u r) ∧ Fresh r v) steps s t) :
    run (real e w) steps s t =ᵈ run (real e u) steps s t :=
  fresh_eq _ _ _ (fun r t h => single_two e base w u gen r t h.1 h.2) steps s t path

end DeviceBinding.PSDatePm.Repeated
