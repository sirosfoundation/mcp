-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedSchedule
import Socket.Proofs.Priv.Perfect

/-! # Repeating the tagged provider construction

The front is freshly prepared from the held credential and public request,
using private coins. The simulator obtains its independent front and role
outputs from public inputs. The old domain for each role is taken at the
start of *this* wallet call, after the observer's reads. Separation inside
a call permits reusing the very same role addresses across calls.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

variable {D E : ι → Type} (tags : ∀ i, OracleImage.Partition (D i) (E i) H)
    (draw : U → Q → ProbComp (Option (F × W))) (L : Q → Providers W F A D R)
    (front : Q → ProbComp (Option F)) (M : Q → Simulators F A D R)

def tagWallet : Wallet Q U W F H R A where
  prep u r := liftComp (draw u r) (unifSpec + (H →ₒ R))
  prove r := taggedProver tags (L r)

def showFront (σ : Cache H R) (z : Option F) : Shown F A H R :=
  (z.map (fun v => (v,[])),σ)

def tagSimulator : Simulator Q F H R A where
  prep r σ := showFront σ <$> front r
  model r := taggedModel tags (M r)
  keep r := tagged_preserves tags (M r)
  retained _ _ _ h := by
    rw [support_map] at h
    obtain ⟨_,_,rfl⟩ := h
    exact fun _ _ e => e

variable [DecidableEq H] [SampleableType R] (p : Plan Q F H R A) (u : U)
    (r : Q) (σ : Cache H R)

theorem start_table :
    ∀ z ∈ support ((tagWallet tags draw L).start u r σ), z.2 = σ := by
  intro z h
  simp only [Wallet.start,tagWallet,roImpl_liftComp,Functor.map_map,support_map] at h
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem start_price :
    tv (expose <$> (tagWallet tags draw L).start u r σ) ((tagSimulator tags front M).prep r σ) ≤
      tv (Option.map Prod.fst <$> draw u r) (front r) := by
  have eq : expose <$> (tagWallet tags draw L).start u r σ =
      showFront (A := A) σ <$> (Option.map Prod.fst <$> draw u r) := by
    simp only [Wallet.start,tagWallet,roImpl_liftComp,Functor.map_map]
    congr 1
    funext a
    cases a <;> rfl
  rw [eq]
  exact Independent.distance_map _ _ _

variable [∀ i, DecidableEq (D i)]

/-- Per-call conditions on fresh provider runs, with the old-address
cover and prices chosen for the current cache. -/
def TaggedBill (price : ℝ≥0∞) : Prop :=
  ∃ (eligible : ι → W → Packet F A → Prop) (δ β : ι → ℝ≥0∞)
    (old : (i : ι) → Finset (D i)),
    Separated tags (p.order r) ∧
    (∀ past i, Next (p.order r) past i → ∀ x v τ,
      (some (x,v),τ) ∈ support (process (taggedProver tags (L r))
        ((tagWallet tags draw L).start u r σ) past) → eligible i v x) ∧
    (∀ i v x, eligible i v x → FreshRole tags (L r) (M r) σ δ β old i v x) ∧
    tv (Option.map Prod.fst <$> draw u r) (front r) +
      ((p.order r).map (fun i => δ i + (old i).card * β i)).sum ≤ price

theorem tagged_bill {price : ℝ≥0∞} (h : TaggedBill tags draw L front M p u r σ price) :
    Bill p (tagWallet tags draw L) u (tagSimulator tags front M) r σ price := by
  obtain ⟨eligible,δ,β,old,sep,inputs,law,le⟩ := h
  refine uniform_bill p _ u _ r σ price (fun i => δ i + (old i).card * β i) ?_
    ((add_le_add (start_price tags draw L front M u r σ) le_rfl).trans le)
  exact at_tag tags (L r) (M r) σ _ _ (p.order r) eligible δ β old
    (start_table tags draw L u r σ) sep inputs law

variable (rounds : List (Round S H R Q (Delivery F A H R))) (s : S)

/-- One common simulator and real-path charges for all holders. A quiet
role can use the empty cover even on a busy table. -/
theorem tagged (price : U → Q → Cache H R → ℝ≥0∞) :
    ∀ v, OnPath (held p (tagWallet tags draw L) v)
      (fun a t => TaggedBill tags draw L front M p v a t (price v a t))
      (rounds.map Round.step) s σ →
      tv (run (held p (tagWallet tags draw L) v) (rounds.map Round.step) s σ)
         (run (sample p (tagSimulator tags front M)) (rounds.map Round.step) s σ) ≤
        expected (held p (tagWallet tags draw L) v) (price v) (rounds.map Round.step) s σ := by
  intro v path
  let : MeasurableSpace (Transcript S Q F A H R) := ⊤
  rw [tv,measureETVDist_comm]
  exact (adaptive _ _ _ _ _).trans
    (charge_expected _ _ (price v) _
      (fun a t h => one p _ v _ a t (tagged_bill tags draw L front M p v a t h))
      _ _ _ path)

end Socket.Credential.Ordered.Repeated
