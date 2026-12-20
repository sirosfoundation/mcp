-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PortableComposition
import Socket.Credential.AsymptoticLoss

/-! # A uniform family of local games

Project to the actual prover for each role and plug the supplied
readers directly into the joint extractor. This does not select
an unrelated algorithm at each security parameter. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Composite

/-- All the local algorithms are fixed before the choice of prover. -/
structure Point where
  F : Type
  R : Type
  U : Type
  G : Type
  PK : Type
  A : Type
  Context : Type
  I : Type
  [msgEq : DecidableEq F]
  L : ℕ
  N : ℕ
  P : ℕ
  S : Fin (P+1) → Type
  X : Fin (P+1) → Type
  Y : Fin (P+1) → Type
  W : Fin (P+1) → Type
  request : I → Request F PK A Context L N P
  commit : Commitment F R U G
  dummy : F
  methods : ∀ i, Method U (S i) (X i) (Y i) (W i)
  ports : ∀ i, Port request commit i (methods i)

namespace Point

attribute [local instance] msgEq
variable (x : Point)

abbrev Index := Fin (x.P+1)
abbrev whole := Modular.build x.request x.commit x.methods x.ports
abbrev adapter (i : x.Index) := (installed x.request x.commit x.methods x.ports i).toAdapter
abbrev system := protocol x.whole x.commit
  (installed x.request x.commit x.methods x.ports) x.dummy
abbrev Writer (T : Type) := Individual.Prover Unit (x.U × Parameters x.S)
  (x.I × x.PK) ((Fin x.N → x.G) × Parameters x.Y) T
abbrev Reader (T : Type) :=
  Individual.Extractor Unit (x.U × Parameters x.S) T (Witness x.whole)
abbrev Coins (T : Type) (i : x.Index) := (x.U × Others x.S i) × T
abbrev Writers (T : x.Index → Type) :=
  ∀ i, Individual.Prover Unit (x.S i) (x.U × x.X i) (x.Y i) (T i)
abbrev Readers (T : x.Index → Type) :=
  ∀ i, Individual.Extractor Unit (x.S i) (T i) (x.W i)
abbrev Reporter := BindingProgram x.U x.F x.R

variable {T : Type} (b : x.Writer T) (r : x.Readers (x.Coins T))

def split : x.Writers (x.Coins T) :=
  projected x.whole x.commit (Composite.program b) x.adapter

def joined : Side.Family x.whole (Composite.program b) :=
  Side.build x.whole x.commit (Composite.program b) x.adapter (fun i => Individual.Task.unpack (r i))

def recover : x.Reader T := extractor x.whole b (x.joined b r)
def report : x.Reporter := binding x.whole (Composite.program b) (x.joined b r)

noncomputable def error : ℝ≥0∞ :=
  (task x.whole x.commit).error (pure ()) b (x.recover b r)

noncomputable def breaks (g : x.Reporter) : ℝ≥0∞ :=
  Pr{let z ← Session.Visible.showWith x.commit.setup g}[Win x.commit z.1 z.2]

variable {D : x.Index → Type} (p : x.Writers D) (e : x.Readers D)

abbrev component (i : x.Index) := (x.methods i).task.single (x.methods i).setup

noncomputable def localLoss (i : x.Index) :=
  (x.component i).error (pure ()) (p i) (e i)

theorem joint :
    x.error b r ≤ (∑ i, x.localLoss (x.split b) r i) + x.breaks (x.report b r) := by
  refine (extraction x.whole x.commit b (x.joined b r)).trans
    (aggregate x.whole x.commit (Composite.program b) (x.joined b r) _ ?_)
  intro i
  exact (transfer x.whole x.commit (Composite.program b) (x.adapter i)
    (Individual.Task.unpack (r i))).trans_eq
      (Individual.Task.local_error _ Prod.fst _ (x.methods i).task (x.methods i).setup
        (r i) (fun z => (x.methods i).proof.independent z.1))

abbrev Row (i : x.Index) := Unit × x.S i × D i × Option (x.W i)

/-- The uniformly sampled role is public. A local prover still
receives only its indicated parameter and its own tape. -/
def challenge : ProbComp (Σ i, x.Row (D := D) i) := do
  let i ← $ᵗ x.Index
  Sigma.mk i <$> (x.component i).trial (pure ()) (p i) (e i)

noncomputable def advantage :=
  Pr{let z ← x.challenge p e}[(x.component z.1).bad (p z.1) z.2]

theorem average :
    ((x.P+1 : ℕ) : ℝ≥0∞) * x.advantage p e = ∑ i, x.localLoss p e i := by
  have prob (i : x.Index) :
      Pr{let j ← $ᵗ x.Index}[j = i] = ((x.P+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.prEvent_uniformSample]
    simp [Index,Finset.filter_eq']
  rw [advantage,challenge,prEvent_bind_eq_sum_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prob,ENNReal.mul_inv_cancel_left (by simp) (by simp),prEvent_map]
  rfl

theorem joint_average :
    x.error b r ≤ ((x.P+1 : ℕ) : ℝ≥0∞) * x.advantage (x.split b) r +
      x.breaks (x.report b r) := by
  rw [average]
  exact x.joint b r

end Point

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
