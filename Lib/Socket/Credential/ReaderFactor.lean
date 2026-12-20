-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.KnowledgeBitGame

/-! # Transferring readers that only use the generated state

A projected prover may use a private random tape to prepare its input.
Suppose the reader on that tape is implemented using only the actual
generated state. It then suffices to approximate that state in
distribution. There is no need to reconstruct the preparer's coins.
Factorization is an extra property of the reader. -/

namespace Socket.Credential.Individual.BitTape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {S X Y W T : Type}
    (f : Task Unit S X Y W) (p : Prover Unit S X Y T) (k : Code T)

def sample := k.encode <$> ($ᵗ Bits k.length : ProbComp _)
noncomputable def sampleFee (μ : ProbComp T) := Session.tv μ (sample k)

def fromState (e : Extractor Unit S T W) : Output S W k.length :=
  fun s z => e () s (k.encode z)

def withSample (μ : ProbComp T) (e : Extractor Unit S T W) : ProbComp (Result S T W) := do
  let t ← μ
  let s ← f.setup ()
  let w ← e () s t
  pure ((),s,t,w)

theorem ordered (e : Extractor Unit S T W) :
    f.trial (pure ()) p e =ᵈ withSample f p.coins e := by
  simp only [Task.trial,pure_bind,withSample]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem encoded (e : Extractor Unit S T W) :
    project k <$> f.trial (pure ()) (bits p k) (extractor (fromState k e)) =ᵈ
      withSample f (sample k) e := by
  simp only [project,Task.trial,pure_bind,withSample,bits,extractor,fromState,
    sample,map_eq_bind_pure_comp,bind_assoc,Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem sample_error (e : Extractor Unit S T W) :
    f.error (pure ()) p e ≤
      f.error (pure ()) (bits p k) (extractor (fromState k e)) + sampleFee k p.coins := by
  let : MeasurableSpace (Result S T W) := ⊤
  let a := f.trial (pure ()) p e
  let b := project k <$> f.trial (pure ()) (bits p k) (extractor (fromState k e))
  have D : measureETVDist a b ≤ sampleFee k p.coins :=
    (measureETVDist_congr (ordered f p e) (encoded f p k e)).trans_le
      (Session.postprocess p.coins (sample k) (fun t => do
        let s ← f.setup ()
        let w ← e () s t
        pure ((),s,t,w)))
  have H := (prEvent_le_prEvent_add_measureETVDist a b (f.bad p) Measurable.of_discrete).trans
    (add_le_add le_rfl D)
  unfold b at H
  rw [prEvent_map] at H
  exact H

theorem sample_exact (μ : ProbComp T) (h : μ =ᵈ sample k) :
    sampleFee k μ = 0 := by
  let : MeasurableSpace T := ⊤
  exact (measureETVDist_eq_zero_iff _ _).mpr h.evalDist_eq

theorem sample_le (μ : ProbComp T) : sampleFee k μ ≤ fee k μ := by
  let : MeasurableSpace T := ⊤
  have H : Prod.fst <$> rebuilt k μ =ᵈ μ := by
    refine EvalDistEq.trans ?_ (show μ >>= pure =ᵈ μ by simp)
    simp only [rebuilt,map_bind]
    refine EvalDistEq.bind_right _ fun t => ?_
    rw [Functor.map_map,map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const (k.restore t) (pure t)
  have K : Prod.fst <$> generated k =ᵈ sample k := by
    simp [sample,generated]
  exact (measureETVDist_congr H.symm K.symm).trans_le
    (distance_map Prod.fst (rebuilt k μ) (generated k))

/-- If the encoding exactly reproduces the desired public state, the
full-tape charge can still include the error in reconstructing hidden
randomness. Every observable test of that randomness gives a lower
bound on that stronger charge. -/
theorem reconstruction_test {Z : Type} (μ : ProbComp T)
    (view : Bits k.length → Z) (valid : T → Z → Prop) :
    Pr{let z ← generated k}[valid z.1 (view z.2)] ≤
      Pr{let z ← rebuilt k μ}[valid z.1 (view z.2)] + fee k μ := by
  let : MeasurableSpace (T × Bits k.length) := ⊤
  have H := prEvent_le_prEvent_add_measureETVDist (generated k) (rebuilt k μ)
    (fun z => valid z.1 (view z.2)) Measurable.of_discrete
  rw [measureETVDist_comm] at H
  exact H

end Socket.Credential.Individual.BitTape
