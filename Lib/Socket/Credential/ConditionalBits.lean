-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ConditionalChallenge
import Socket.Credential.ReaderAlternatives

/-! # When the reader needs only the state generated after setup

Run one issuer simulation on the complete parameter vector after
inserting the challenged parameter. The reader must have an eligible
implementation on the visible state. It need not reconstruct the
coins used to simulate the issuer. The approximation concerns the
joint distribution of all public parameters and that state. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional.Given

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
    {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)
    (μ : U × Parameters S → ProbComp T)

local notation "Base" => U × Parameters S × T

open Individual.BitTape (Bits)

variable (i : Fin (P+1))

structure Supply (U T : Type) {n : ℕ} (S : Fin n → Type) (i : Fin n) where
  length : ℕ
  generate : S i → Bits length → U × Others S i × T

variable (v : Supply U T S i)

def full (s : S i) (w : Bits v.length) : U × Parameters S × T :=
  let z := v.generate s w
  (z.1,insertAt i z.2.1 s,z.2.2)

def model (q : ProbComp (S i)) : ProbComp (U × Parameters S × T) := do
  let s ← q
  full i v s <$> ($ᵗ Bits v.length)

noncomputable def fee (q : ProbComp (S i)) :=
  Session.tv (start (k := k) c μ) (model i v q)

variable {i} {X W : Type} {f : Individual.Task U (S i) X (Y i) W}
    (a : Adapter m c i f)

def algorithm : Individual.BitTape.Algorithm (S i) (U × X) (Y i) v.length :=
  fun s w =>
    let x := full i v s w
    let o := sent b x
    ((x.1,a.statement o.index o.issuer o.commitments),o.proofs i)

abbrev Procedure (U T : Type) {n : ℕ} (S : Fin n → Type) (W : Type) :=
  U × Parameters S × T → ProbComp (Option W)

variable (e : Procedure U T S W)

def read : ReadAt m b i := fun x => Option.map (a.decode (sent b x).index) <$> e x

def complete (x : U × Parameters S × T) : ProbComp (Projected m b i) :=
  Sigma.mk x <$> read m c b a e x

def run (s : S i) (w : Bits v.length) := e (full i v s w)

def release (z : Unit × S i × Bits v.length × Option W) : Projected m b i :=
  let x := full i v z.2.1 z.2.2.1
  ⟨x,z.2.2.2.map (a.decode (sent b x).index)⟩

variable (q : ProbComp (S i)) (r : Individual.BitTape.Output (S i) W v.length)

def Factors : Prop := ∀ s w, r s w =ᵈ run v e s w

local notation "client" => (Individual.BitTape.prover (algorithm m c b v a))
local notation "extract" => (Individual.BitTape.extractor r)

theorem simulated (h : Factors v e r) :
    (model i v q >>= complete m c b a e) =ᵈ
      release m c b v a <$> (f.single q).trial (pure ()) client extract := by
  simp only [model,complete,read,release,Individual.Task.trial,Individual.Task.single,
    Individual.BitTape.prover,Individual.BitTape.extractor,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right q fun s => ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  exact EvalDistEq.bind_left (h s w).symm _

theorem bad (z : Unit × S i × Bits v.length × Option W)
    (miss : missed m c b i (release m c b v a z)) :
    (f.single q).bad client z := by
  let w := v.generate z.2.1 z.2.2.1
  exact missed_bad m c b a ((w.1,w.2.1),z.2.1,w.2.2,z.2.2.2) miss

theorem transfer (h : Factors v e r) :
    Pr{let z ← localRun m c b μ i (read m c b a e)}[missed m c b i z] ≤
      (f.single q).error (pure ()) client extract + fee (k := k) c μ i v q := by
  let : MeasurableSpace (Projected m b i) := ⊤
  have H := prEvent_le_prEvent_add_measureETVDist
    (start (k := k) c μ >>= complete m c b a e)
    (model i v q >>= complete m c b a e) (missed m c b i) Measurable.of_discrete
  refine H.trans (add_le_add ?_ (Session.postprocess _ _ (complete m c b a e)))
  rw [(simulated m c b v a e q r h).prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ (bad m c b v a q)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional.Given
