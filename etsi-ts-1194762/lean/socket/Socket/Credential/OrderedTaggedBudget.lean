-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedAssigned
import Socket.Proofs.ZK.Entry

/-! # The finite tagged budget from standalone provider laws

A request fixes an ordered family of tagged programs. Establish their
fresh local simulation distances and one visit bound per prior address.
The session charges an old address at most once per presentation, because
the images of the roles used in that presentation are disjoint.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

abbrev LocalLimit {D T : Type} (P : Program D R T) (n : ℕ) :=
  IsQueryBoundP P (· matches .inr _) n

theorem translated_calls {D T : Type} (embed : D → H) (P : Program D R T) (n : ℕ)
    (h : LocalLimit P n) :
    IsQueryBoundP (simulateQ (OracleImage.translate embed) P) (· matches .inr _) n := by
  unfold LocalLimit at h
  induction P using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind i next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind,simulateQ_spec_query]
    cases i <;> simp only [OracleImage.translate,isQueryBoundP_query_bind_iff]
    · exact ⟨Or.inl (by simp),fun t => ih t _ (by simpa using h.2 t)⟩
    · exact ⟨by simpa using h.1,fun t => ih t _ (by simpa using h.2 t)⟩

variable {D E : ι → Type} (tags : ∀ i, OracleImage.Partition (D i) (E i) H)
    (draw : U → Q → ProbComp (Option (F × W))) (L : Q → Providers W F A D R)
    (front : Q → ProbComp (Option F)) (M : Q → Simulators F A D R)
variable [DecidableEq H] [SampleableType R] [∀ i, DecidableEq (D i)]
    (p : Plan Q F H R A) (u : U) (r : Q) (g : ℕ) (fixed rate : ℝ≥0∞)

/-- All simulation and visit estimates refer to the fresh standalone
programs. The caller must establish eligibility on real prefixes for each
earlier table. The holder and verifier each supply a logical query cap. -/
def TaggedContract : Prop :=
  Separated tags (p.order r) ∧
  (∃ (wallet verifier : ι → ℕ),
    (∀ i ∈ p.order r, ∀ v x, LocalLimit (L r i v x) (wallet i)) ∧
    (∀ f (a : Sigma A), a.1 ∈ p.order r →
      IsQueryBoundP ((p.check r).verify f a) (· matches .inr _) (verifier a.1)) ∧
    ((p.order r).map wallet).sum + ((p.order r).map verifier).sum ≤ g) ∧
  ∃ (eligible : ι → W → Packet F A → Prop) (δ : ι → ℝ≥0∞),
    (∀ σ past i, Next (p.order r) past i → ∀ x v τ,
      (some (x,v),τ) ∈ support (process (taggedProver tags (L r))
        ((tagWallet tags draw L).start u r σ) past) → eligible i v x) ∧
    (∀ i v x, eligible i v x →
      tv (LocalCache.fresh (L r i v x)) (M r i x) ≤ δ i ∧
      ∀ a, LocalCache.visit (L r i v x) a ≤ rate) ∧
    tv (Option.map Prod.fst <$> draw u r) (front r) + ((p.order r).map δ).sum ≤ fixed

theorem tagged_certified (h : TaggedContract tags draw L front M p u r g fixed rate) :
    Certified p (tagWallet tags draw L) u (tagSimulator tags front M)
      r g (fun m => fixed + (m : ℝ≥0∞) * rate) := by
  obtain ⟨sep,⟨wallet,verifier,roles,check,cap⟩,eligible,δ,input,law,le⟩ := h
  constructor
  · refine ⟨⟨0,wallet,verifier⟩,⟨isQueryBoundP_liftComp_zero (draw u r),?_,check⟩,?_⟩
    · intro i hi v x
      exact translated_calls (tags i).left (L r i v x) (wallet i) (roles i hi v x)
    · simpa only [Cost.total,Nat.zero_add] using cap
  intro t n size
  obtain ⟨l,len,covered⟩ := size
  have count := (List.toFinset_card_le (l := l)).trans len
  apply tagged_bill tags draw L front M p u r t
  refine ⟨eligible,δ,fun _ => rate,assigned tags l.toFinset,sep,input t,?_,?_⟩
  · intro i v x hv
    refine ⟨(law i v x hv).1,?_,fun a _ => (law i v x hv).2 a⟩
    intro z _ a ha _
    rw [assigned_iff,List.mem_toFinset]
    exact covered _ ha
  · refine (add_le_add le_rfl (assigned_cost tags l.toFinset (p.order r) sep δ rate)).trans ?_
    rw [← add_assoc]
    exact add_le_add le (by gcongr)

variable (rounds : List (Round S H R Q (Delivery F A H R))) (s : S) (σ : Cache H R)

/-- For k presentations, an initial cover of size n and at most q observer
reads per round, the visit term is (k(n+q)+(g+q)·choose(k,2))·rate.
Repeated addresses, revisited requests and late failures are allowed. -/
theorem tagged_affine (n : ℕ) (size : CacheSize σ n) (q : ℕ)
    (limit : ∀ a ∈ rounds, a.queries ≤ q) (allowed : U → Q → Prop)
    (localProofs : ∀ v a, allowed v a →
      TaggedContract tags draw L front M p v a g fixed rate) :
    ∀ v, OnPath (held p (tagWallet tags draw L) v)
      (fun a _ => allowed v a) (rounds.map Round.step) s σ →
      tv (run (held p (tagWallet tags draw L) v) (rounds.map Round.step) s σ)
         (run (sample p (tagSimulator tags front M)) (rounds.map Round.step) s σ) ≤
        budget rounds.length n q g fixed rate :=
  common p (tagWallet tags draw L) (tagSimulator tags front M)
    rounds s σ n size q g fixed rate limit allowed
    (fun v a ok => tagged_certified tags draw L front M p v a g fixed rate (localProofs v a ok))

end Socket.Credential.Ordered.Repeated
