-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RefreshedOpenings

/-! # Simulation with statistical hiding and shared public setup

First simulate local proofs on the original commitments. Then
replace exactly one joint law of parameters and commitments. The
observable part of this replacement is also a lower bound for any
simulator that uses these dummy commitments. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N P : ℕ} {S Y : Fin (P+1) → Type}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    (d : System (R := R) (G := G) (U := U) X S Y)
    (s : Simulator (G := G) (U := U) X S Y)
    (pk : PK) (w : X.Witness) (dummy : F)

def finishSimulation (z : U × (Fin N → G)) : ProbComp (U × Transcript N G S Y) :=
  Prod.mk z.1 <$> (Prod.mk z.2 <$> together (s.params z.1)
    (fun i a => s.prove z.1 pk i a (X.publicInput i z.2)))

def middle (m : Fin N → F) (u : U) : ProbComp (Transcript N G S Y) :=
  twoStage (s.params u) (c.vector u m <$> c.tape N u) id
    (fun v i a => s.prove u pk i a (X.publicInput i v))

theorem constantVector (u : U) :
    c.vector u (fun _ : Fin N => dummy) <$> c.tape N u = (c.withDummy dummy).zeros N u :=
  Commitment.product_map (fun _ : Fin N => c.apply u dummy) (fun _ => c.coins u)

theorem idealLaw (m : Fin N → F) :
    (c.shownVector m >>= finishSimulation X s pk) =ᵈ
      Commitment.exposed c.setup (middle X c s pk m) := by
  simp only [Commitment.shownVector,Commitment.exposed,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  unfold middle
  have H := (twoStage_law (s.params u) (c.vector u m <$> c.tape N u) id
    (fun v i a => s.prove u pk i a (X.publicInput i v))).map (Prod.mk u)
  simp only [map_bind,bind_map_left,finishSimulation,id_eq] at H ⊢
  exact H.symm

theorem dummyLaw :
    (c.shownVector (fun _ : Fin N => dummy) >>= finishSimulation X s pk) =ᵈ
      simulate X (c.withDummy dummy) s pk := by
  refine (idealLaw X c s pk _).trans ?_
  unfold simulate Commitment.exposed
  refine EvalDistEq.bind_right c.setup fun u => ?_
  rw [middle,constantVector]
  exact EvalDistEq.rfl

theorem sameCoins (δ : Fin (P+1) → ℝ≥0∞)
    (proofs : ∀ u ∈ support c.setup, LocalPrivacy X c d s u pk δ) (ok : X.Valid pk w) :
    distance (present X c d pk w)
      (c.shownVector (w.messages ∘ X.committed) >>= finishSimulation X s pk) ≤ ∑ i, δ i := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSpace (U × Transcript N G S Y) := ⊤
  let m := w.messages ∘ X.committed
  have first (u : U) (hu : u ∈ support c.setup) :
      distance (presentAt X c d u pk w) (middle X c s pk m u) ≤ ∑ i, δ i := by
    refine le_trans (twoStage_privacy _ _ _ _ _ _ _ 0 δ (le_of_eq (distance_self _))
      (fun r _ i => proofs u hu i _ _ _ (valid_local X c u pk w ok r i))) ?_
    exact (add_zero _).le
  refine (measureETVDist_congr EvalDistEq.rfl (idealLaw X c s pk m)).trans_le ?_
  have bound := measureETVDist_bind_bind_le_lintegral c.setup
    (fun u => Prod.mk u <$> presentAt X c d u pk w)
    (fun u => Prod.mk u <$> middle X c s pk m u)
    Measurable.of_discrete Measurable.of_discrete (fun _ => ∑ i, δ i)
    (ae_evalDist_of_forall_mem_support c.setup fun u hu =>
      (distance_map _ _ _).trans (first u hu))
  simp at bound
  exact bound


noncomputable def setupLoss : ℝ≥0∞ :=
  distance (c.shownVector (w.messages ∘ X.committed))
    (c.shownVector (fun _ : Fin N => dummy))

theorem statisticalCommitment (δ : Fin (P+1) → ℝ≥0∞)
    (proofs : ∀ u ∈ support c.setup, LocalPrivacy X c d s u pk δ) (ok : X.Valid pk w) :
    distance (present X c d pk w) (simulate X (c.withDummy dummy) s pk) ≤
      (∑ i, δ i) + setupLoss X c w dummy := by
  let : MeasurableSpace (U × Transcript N G S Y) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl (dummyLaw X c s pk dummy).symm).trans_le ?_
  exact (measureETVDist_triangle _
    (c.shownVector (w.messages ∘ X.committed) >>= finishSimulation X s pk) _).trans
    (add_le_add (sameCoins X c d s pk w δ proofs ok) (Session.postprocess _ _ _))

def extractCommitments (v : U × Transcript N G S Y) := (v.1,v.2.1)

theorem shownReal :
    extractCommitments <$> present X c d pk w =ᵈ c.shownVector (w.messages ∘ X.committed) := by
  simp only [present,presentAt,twoStage,Commitment.shownVector,Commitment.exposed,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,extractCommitments]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (packages (d.params u)) _)
  refine EvalDistEq.bind_right _ fun _ => ?_
  refine EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem shownSimulated :
    extractCommitments <$> simulate X (c.withDummy dummy) s pk =ᵈ
      c.shownVector (fun _ : Fin N => dummy) := by
  refine ((dummyLaw X c s pk dummy).symm.map extractCommitments).trans ?_
  rw [map_bind]
  have E : ((c.shownVector (fun _ : Fin N => dummy)) >>= pure) =ᵈ
      c.shownVector (fun _ : Fin N => dummy) := by rw [bind_pure]
  refine EvalDistEq.trans ?_ E
  refine EvalDistEq.bind_right _ fun z => ?_
  simp only [finishSimulation,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,extractCommitments]
  exact EvalDistEq.bind_const _ _

theorem setupBound :
    setupLoss X c w dummy ≤
      ∑ i, distance (c.single (w.messages (X.committed i))) (c.single dummy) := by
  obtain ⟨u,_⟩ := support_nonempty c.setup
  obtain ⟨r,_⟩ := support_nonempty (c.coins u)
  have noKeep : ∀ j : Fin N, false = true → (w.messages ∘ X.committed) j = dummy :=
    fun _ e => nomatch e
  have E := c.opening_distance (fun _ : Fin N => false) r
    (w.messages ∘ X.committed) (fun _ => dummy) noKeep
  exact E.ge.trans (c.vectorPayment _ _ _ _ noKeep)

end Socket.Credential.Disclosure.Abstract
