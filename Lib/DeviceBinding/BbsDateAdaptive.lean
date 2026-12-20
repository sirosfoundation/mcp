-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateState
import Socket.Credential.SessionOracle

/-! # Repeated BBS and DATE observations

One attempt per adaptive request, including every abort and final
table. The simulation input includes one auxiliary issuer sample.
The direct comparison between two holders needs no such input. The
raw commitment vector is sampled anew at each request. The session
uses the logical tagged table and uniform scalar tapes. -/

namespace DeviceBinding.BbsDate.Repeated
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
open Config Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U : ℕ} {S A Msg : Type} {C : Config L N Msg}
local notation "Cache₂" => Single.Table
local notation "Addr" => Addresses
local notation "Query" => C.Single U
local notation "Y" => Single.Output L N Msg
local notation "Steps" => List (Step S Cache₂ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₂ Query Y
variable (w u : Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (aux : IssuerSample BlsG1)

noncomputable def real : Kernel Query Cache₂ Y :=
  fun r t => r.wallet w t

noncomputable def publicSim : Kernel Query Cache₂ Y :=
  fun r t => r.publicWallet aux t

/-- Infimum over finite covers of the occupied cells for this public
request. The loss is top if no finite cover exists. -/
noncomputable def price (r : Query) (t : Cache₂) : ℝ≥0∞ :=
  ⨅ p : Finset Addr, ⨅ _ : r.Covers t p,
    (p.card : ℝ≥0∞) / blsOrder

theorem price_le (r : Query) (t : Cache₂) {p : Finset Addr}
    (h : r.Covers t p) :
    price r t ≤ (p.card : ℝ≥0∞) / blsOrder :=
  iInf_le_of_le p (iInf_le_of_le h le_rfl)

theorem price_size (r : Query) (t : Cache₂) (n : ℕ) (ht : CacheSize t n) :
    price r t ≤ (n : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  obtain ⟨l,len,covered⟩ := ht
  have cov : r.Covers t l.toFinset :=
    fun x _ hx => List.mem_toFinset.mpr (covered x hx)
  refine (price_le r t cov).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul' (by exact_mod_cast (List.toFinset_card_le l).trans len) le_rfl


theorem single_sim (gen : aux.Valid x)
    (r : Query) (t : Cache₂) (ok : r.Eligible w x) :
    tv (real w r t) (publicSim aux r t) ≤ price r t :=
  le_iInf fun _ => le_iInf fun hp => r.privacy w x ok aux gen t hp

theorem single_two (r : Query) (t : Cache₂)
    (ok : r.Eligible w x) (ok' : r.Eligible u x) :
    tv (real w r t) (real u r t) ≤ price r t :=
  le_iInf fun _ => le_iInf fun hp => r.twoCredentials w x ok u ok' t hp

theorem adaptivePrivacy (gen : aux.Valid x)
    (steps : Steps) (s : S) (t : Cache₂)
    (good : OnPath (publicSim aux) (fun r _ => r.Eligible w x) steps s t) :
    tv (run (real w) steps s t) (run (publicSim aux) steps s t) ≤
      expected (publicSim aux) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (single_sim w x aux gen) steps s t good)

theorem adaptiveTwo
    (steps : Steps) (s : S) (t : Cache₂)
    (good : OnPath (real u) (fun r _ => r.Eligible w x ∧ r.Eligible u x) steps s t) :
    tv (run (real w) steps s t) (run (real u) steps s t) ≤
      expected (real u) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (fun r t h => single_two w u x r t h.1 h.2) steps s t good)

theorem adaptiveObservation
    (steps : Steps) (s : S) (t : Cache₂)
    (good : OnPath (real u) (fun r _ => r.Eligible w x ∧ r.Eligible u x) steps s t)
    (observe : Log → ProbComp A) :
    tv (run (real w) steps s t >>= observe) (run (real u) steps s t >>= observe) ≤
      expected (real u) price steps s t :=
  (postprocess _ _ observe).trans (adaptiveTwo w u x steps s t good)


theorem real_growth (r : Query) (t : Cache₂) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (real w r t), CacheSize z.2 (n+2) :=
  fun _ hz => (r.wallet_cache w t hz).growth n ht

theorem sim_growth (r : Query) (t : Cache₂) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (publicSim aux r t), CacheSize z.2 (n+2) :=
  fun _ hz => (r.public_cache aux t hz).growth n ht

/-- k presentations and at most q observer queries before each.
With an empty table and no observer queries the numerator reduces
to k(k−1). Distinct request scopes admit a sharper exact law. -/
noncomputable def allowance (k n q : ℕ) : ℝ≥0∞ :=
  ((k * (n+q) + (2+q) * k.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

theorem schedule_le (rounds : Rounds) (n q : ℕ) (cap : ∀ a ∈ rounds, a.queries ≤ q) :
    schedule (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 2 rounds n ≤
      allowance rounds.length n q := by
  simpa only [allowance,div_eq_mul_inv,zero_add,mul_zero] using
    affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 2 rounds n q cap

theorem oraclePrivacy (gen : aux.Valid x)
    (rounds : Rounds) (s : S) (t : Cache₂) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (publicSim aux) (fun r _ => r.Eligible w x) (rounds.map Round.step) s t) :
    tv (run (real w) (rounds.map Round.step) s t)
      (run (publicSim aux) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real w) (publicSim aux) (fun r => r.Eligible w x)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 2
    (fun r ok u m hu => (single_sim w x aux gen r u ok).trans (price_size r u m hu))
    (fun r _ => sim_growth aux r) rounds s t n ht good).trans (schedule_le rounds n q cap)

theorem oracleTwo
    (rounds : Rounds) (s : S) (t : Cache₂) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (real u) (fun r _ => r.Eligible w x ∧ r.Eligible u x)
      (rounds.map Round.step) s t) :
    tv (run (real w) (rounds.map Round.step) s t)
      (run (real u) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real w) (real u) (fun r => r.Eligible w x ∧ r.Eligible u x)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 2
    (fun r ok t m h => (single_two w u x r t ok.1 ok.2).trans (price_size r t m h))
    (fun r _ => real_growth u r) rounds s t n ht good).trans (schedule_le rounds n q cap)

def Fresh (r : Query) (t : Cache₂) :=
  ∀ x, r.InScope x → t x = none

theorem free (r : Query) (t : Cache₂) (h : Fresh r t) : price r t ≤ 0 := by
  refine (price_le r t (p := ∅) ?_).trans ?_
  · intro j sc hit
    rw [h _ sc] at hit
    cases hit
  · simp

theorem fresh_eq (left right : Kernel Query Cache₂ Y) (ok : Query → Prop)
    (localBound : ∀ r t, ok r → tv (left r t) (right r t) ≤ price r t)
    (steps : Steps) (s : S) (t : Cache₂)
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

theorem freshPrivacy (gen : aux.Valid x)
    (steps : Steps) (s : S) (t : Cache₂)
    (path : OnPath (publicSim aux) (fun r u => r.Eligible w x ∧ Fresh r u) steps s t) :
    run (real w) steps s t =ᵈ run (publicSim aux) steps s t :=
  fresh_eq _ _ _ (single_sim w x aux gen) steps s t path

theorem freshTwo
    (steps : Steps) (s : S) (t : Cache₂)
    (path : OnPath (real u) (fun r v => (r.Eligible w x ∧ r.Eligible u x) ∧ Fresh r v) steps s t) :
    run (real w) steps s t =ᵈ run (real u) steps s t :=
  fresh_eq _ _ _ (fun r t h => single_two w u x r t h.1 h.2) steps s t path

end DeviceBinding.BbsDate.Repeated
