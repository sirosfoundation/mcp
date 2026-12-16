-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedGrowth
import Socket.Credential.OrderedHistory

/-! # A bounded observer and cumulative loss on the real histories

The per-request contract is on the three call budgets and the simulation
laws of preparation and individual providers. The simulator is the same
for the entire class of holders and has no growth requirement. The size
parameter includes every prior observer, wallet and verifier insertion.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

variable [DecidableEq H] [SampleableType R]
    (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A)

/-- The budget and local laws apply to the particular request,
at every initial table of the indicated size. -/
structure Certified (r : Q) (g : ℕ) (price : ℕ → ℝ≥0∞) : Prop where
  calls : ∃ c, Limited p w u r c ∧ c.total (p.order r) ≤ g
  localLaws : ∀ t n, CacheSize t n → Bill p w u b r t (price n)

variable (rounds : List (Round S H R Q (Delivery F A H R))) (s : S) (σ : Cache H R)

theorem priced (n : ℕ) (size : CacheSize σ n) (g : ℕ) (price : ℕ → ℝ≥0∞)
    (path : OnPath (held p w u) (fun r _ => Certified p w u b r g price)
      (rounds.map Round.step) s σ) :
    tv (run (held p w u) (rounds.map Round.step) s σ)
       (run (sample p b) (rounds.map Round.step) s σ) ≤ schedule price g rounds n := by
  let : MeasurableSpace (Transcript S Q F A H R) := ⊤
  rw [tv,measureETVDist_comm]
  refine oracle_bound (sample p b) (held p w u)
    (fun r => Certified p w u b r g price) price g ?_ ?_ rounds s σ n size path
  · intro r hr t m hm
    exact one p w u b r t (hr.localLaws t m hm)
  · intro r hr t m hm z hz
    obtain ⟨c,ok,le⟩ := hr.calls
    obtain ⟨l,len,cover⟩ := growth p w u r c ok t m hm hz
    exact ⟨l,len.trans (Nat.add_le_add_left le m),cover⟩

noncomputable def budget (k n q g : ℕ) (fixed rate : ℝ≥0∞) : ℝ≥0∞ :=
  k * fixed + ((k * (n + q) + (g + q) * k.choose 2 : ℕ) : ℝ≥0∞) * rate

/-- At most q logical oracle calls per observer round, g more calls
for an entire proof and its verification. A separate public simulator
setup may be fixed once before selecting an eligible credential. -/
theorem affine (n : ℕ) (size : CacheSize σ n) (q g : ℕ) (fixed rate : ℝ≥0∞)
    (limit : ∀ a ∈ rounds, a.queries ≤ q)
    (path : OnPath (held p w u)
      (fun r _ => Certified p w u b r g (fun m => fixed + (m : ℝ≥0∞) * rate))
      (rounds.map Round.step) s σ) :
    tv (run (held p w u) (rounds.map Round.step) s σ)
       (run (sample p b) (rounds.map Round.step) s σ) ≤
      budget rounds.length n q g fixed rate :=
  (priced p w u b rounds s σ n size g _ path).trans
    (affine_schedule fixed rate g rounds n q limit)

private theorem onPath_of {X T V Y : Type} (k : Kernel X T Y)
    {l r : X → T → Prop} (h : ∀ x t, l x t → r x t)
    {steps : List (Step V T X Y)} {v t} (ok : OnPath k l steps v t) :
    OnPath k r steps v t := by
  induction steps generalizing v t with
  | nil => trivial
  | cons step tail ih =>
    intro i hi
    have e := ok i hi
    exact ⟨h _ _ e.1,fun out ho => ih (e.2 out ho)⟩

/-- Public choices are fixed outside the credential quantifier.
The installer specifies the relation between requests (including allowed
leakage) and eligible holders and must justify every reachable choice. -/
theorem common (n : ℕ) (size : CacheSize σ n) (q g : ℕ) (fixed rate : ℝ≥0∞)
    (limit : ∀ a ∈ rounds, a.queries ≤ q) (allowed : U → Q → Prop)
    (localProofs : ∀ v r, allowed v r →
      Certified p w v b r g (fun m => fixed + (m : ℝ≥0∞) * rate)) :
    ∀ v, OnPath (held p w v) (fun r _ => allowed v r) (rounds.map Round.step) s σ →
      tv (run (held p w v) (rounds.map Round.step) s σ)
         (run (sample p b) (rounds.map Round.step) s σ) ≤
        budget rounds.length n q g fixed rate := by
  intro v hv
  exact affine p w v b rounds s σ n size q g fixed rate limit
    (onPath_of _ (fun r _ hr => localProofs v r hr) hv)

/-- This comparison requires both credentials to admit the same public
simulation on their allowed requests. The two charges reflect their own
reachable histories. -/
theorem same_public (v : U) (left right : Q → Cache H R → ℝ≥0∞)
    (lp : OnPath (held p w u) (fun r t => Bill p w u b r t (left r t))
      (rounds.map Round.step) s σ)
    (rp : OnPath (held p w v) (fun r t => Bill p w v b r t (right r t))
      (rounds.map Round.step) s σ) :
    tv (run (held p w u) (rounds.map Round.step) s σ)
       (run (held p w v) (rounds.map Round.step) s σ) ≤
      expected (held p w u) left (rounds.map Round.step) s σ +
      expected (held p w v) right (rounds.map Round.step) s σ := by
  let : MeasurableSpace (Transcript S Q F A H R) := ⊤
  refine (measureETVDist_triangle _ (run (sample p b) (rounds.map Round.step) s σ) _).trans
    (add_le_add (expected_bound p w u b rounds s σ left lp) ?_)
  rw [measureETVDist_comm]
  exact expected_bound p w v b rounds s σ right rp

end Socket.Credential.Ordered.Repeated
