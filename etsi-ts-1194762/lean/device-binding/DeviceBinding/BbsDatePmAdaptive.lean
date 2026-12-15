-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmSession

/-! # Complete adaptive triple histories

A choice between the two sampler laws is public at each step. An
observer with access to the shared logical oracle may issue bounded
additional calls. Matching disclosures, visible pseudonym and issuer
are required on reachable requests. -/

namespace DeviceBinding.BbsDatePm.Repeated
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
open Config Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {S A Msg : Type}
local notation "Cache₃" => Cache Addresses FieldWord
local notation "Addr" => Addresses
local notation "Query" => Request L N U k Msg
local notation "Y" => Option (Decorated (Packet L N k Msg))
local notation "Steps" => List (Step S Cache₃ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₃ Query Y
local notation "Person" => Query → Witness BLSScalar BlsG1 U N
variable (w u : Request L N U k Msg → Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (aux : IssuerSample BlsG1)

theorem adaptivePrivacy (gen : aux.Valid x)
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (publicSim aux) (fun r _ => Eligible w x r) steps s t) :
    tv (run (real w) steps s t) (run (publicSim aux) steps s t) ≤
      expected (publicSim aux) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (single_sim w x aux gen) steps s t good)

theorem adaptiveTwo
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real u) (fun r _ => Eligible w x r ∧ Eligible u x r) steps s t) :
    tv (run (real w) steps s t) (run (real u) steps s t) ≤
      expected (real u) price steps s t :=
  (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _
    (fun r t h => single_two w u x r t h.1 h.2) steps s t good)

theorem adaptiveObservation
    (steps : Steps) (s : S) (t : Cache₃)
    (good : OnPath (real u) (fun r _ => Eligible w x r ∧ Eligible u x r) steps s t)
    (observe : Log → ProbComp A) :
    tv (run (real w) steps s t >>= observe) (run (real u) steps s t >>= observe) ≤
      expected (real u) price steps s t :=
  (postprocess _ _ observe).trans (adaptiveTwo w u x steps s t good)


/-- Worst case including observer queries on all three tags. -/
noncomputable def allowance (k n q : ℕ) : ℝ≥0∞ :=
  ((k * (n+q) + (3+q) * k.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

theorem schedule_le (rounds : Rounds) (n q : ℕ) (cap : ∀ a ∈ rounds, a.queries ≤ q) :
    schedule (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3 rounds n ≤
      allowance rounds.length n q := by
  simpa only [allowance,div_eq_mul_inv,zero_add,mul_zero] using
    affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 3 rounds n q cap

theorem oraclePrivacy (gen : aux.Valid x)
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (publicSim aux) (fun r _ => Eligible w x r) (rounds.map Round.step) s t) :
    tv (run (real w) (rounds.map Round.step) s t)
      (run (publicSim aux) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real w) (publicSim aux) (fun r => Eligible w x r)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok u m hu => (single_sim w x aux gen r u ok).trans (price_size r u m hu))
    (fun r ok => sim_growth w x aux gen r ok) rounds s t n ht good).trans (schedule_le rounds n q cap)

theorem oracleTwo
    (rounds : Rounds) (s : S) (t : Cache₃) (n q : ℕ) (ht : CacheSize t n)
    (cap : ∀ a ∈ rounds, a.queries ≤ q)
    (good : OnPath (real u) (fun r _ => Eligible w x r ∧ Eligible u x r)
      (rounds.map Round.step) s t) :
    tv (run (real w) (rounds.map Round.step) s t)
      (run (real u) (rounds.map Round.step) s t) ≤ allowance rounds.length n q :=
  (oracle_bound (real w) (real u) (fun r => Eligible w x r ∧ Eligible u x r)
    (fun k => (k : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3
    (fun r ok t m h => (single_two w u x r t ok.1 ok.2).trans (price_size r t m h))
    (fun r _ => real_growth u r) rounds s t n ht good).trans (schedule_le rounds n q cap)

def Fresh (r : Query) (t : Cache₃) :=
  ∀ x, r.cfg.InScope r.p x → t x = none

theorem free (r : Query) (t : Cache₃) (h : Fresh r t) : price r t ≤ 0 := by
  refine (price_le r t (p := ∅) ?_).trans ?_
  · intro j sc hit
    rw [cache_split,h _ sc] at hit
    cases hit
  · simp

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

theorem freshPrivacy (gen : aux.Valid x)
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (publicSim aux) (fun r u => Eligible w x r ∧ Fresh r u) steps s t) :
    run (real w) steps s t =ᵈ run (publicSim aux) steps s t :=
  fresh_eq _ _ _ (single_sim w x aux gen) steps s t path

theorem freshTwo
    (steps : Steps) (s : S) (t : Cache₃)
    (path : OnPath (real u) (fun r v => (Eligible w x r ∧ Eligible u x r) ∧ Fresh r v) steps s t) :
    run (real w) steps s t =ᵈ run (real u) steps s t :=
  fresh_eq _ _ _ (fun r t h => single_two w u x r t h.1 h.2) steps s t path

end DeviceBinding.BbsDatePm.Repeated
