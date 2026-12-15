-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.JointSetupTape
import Socket.Credential.AbstractKnowledge

/-! # A statement selected by the prover after public setup

A public index can determine the context, disclosures, the subset of
signed coordinates and all additional module inputs. The prover chooses
this index, the issuer key and the actual proof objects in a single run.
Type dependencies retain the witness type of the chosen statement.

This is a proof of knowledge game. Issuance queries and authentication
of a particular issuer key are separate questions. -/

namespace Socket.Credential.Disclosure.Abstract.Selected

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}

structure Protocol (F R U G PK A Context I : Type) (L N P : ℕ)
    (S Z Y : Fin (P+1) → Type) (k : Ceremony U S Z) where
  request : I → Request F PK A Context L N P
  system : (x : I) → System (R := R) (G := G) (U := U) (request x) S Y
  same : ∀ x, (system x).params = k.params

structure Packet (G PK I : Type) (N : ℕ) (Y : Fin (P+1) → Type) where
  index : I
  issuer : PK
  commitments : Fin N → G
  proofs : ∀ j, Y j

structure Client (U G PK I T : Type) (N : ℕ) (S Y : Fin (P+1) → Type) where
  coins : ProbComp T
  prove : U → Parameters S → T → Packet G PK I N Y

variable (k : Ceremony U S Z)
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T
local notation "Draw" => Parameters S × Parameters Z

variable {k}
def sent (x : Base) := b.prove x.1 x.2.1 x.2.2
def active (x : Base) := m.request (sent b x).index

abbrev Actual := Σ x : Base, Readings (active m b x) R
abbrev Projected (i : Fin (P+1)) := Σ x : Base, Option (Evidence (active m b x) R i)

/-- The index itself is determined by the public local challenge,
the auxiliary tape and the prover tape. It selects the output type.
A projected reader can recompute it using the public prover code. -/
abbrev Reader (T : Type) (i : Fin (P+1)) :=
  U → S i → Parameters Z → T → (x : I) → ProbComp (Option (Evidence (m.request x) R i))

abbrev Readers (T : Type) := ∀ i, Reader m T i

def accepts (x : Base) : Prop :=
  let o := sent b x
  accepted (m.request o.index) (m.system o.index) x.1 o.issuer
    (o.commitments,Independent.zip x.2.1 o.proofs)

def succeeds (z : Actual m b) : Prop :=
  let o := sent b z.1
  Returned (m.request o.index) c z.1.1 o.issuer o.commitments z.2

def missed (i : Fin (P+1)) (z : Projected m b i) : Prop :=
  let o := sent b z.1
  let X := m.request o.index
  checks X (m.system o.index) z.1.1 o.issuer i (z.1.2.1 i)
      o.commitments (o.proofs i) ∧
    ¬ Correct X c z.1.1 o.issuer o.commitments i z.2

variable (e : Readers m T)

/-- A single challenge at coordinate i. The only other input to the
projected prover is its own independent tape, consisting of v and t. -/
def challenged (i : Fin (P+1)) (r : Reader m T i) : ProbComp (Projected m b i) := do
  let u ← c.setup
  let a ← k.params u i
  let v ← packages k.draw
  let t ← b.coins
  let x := (u,k.install u i a v,t)
  let w ← r u a v t (sent b x).index
  pure ⟨x,w⟩

noncomputable def localError (i : Fin (P+1)) (r : Reader m T i) : ℝ≥0∞ :=
  Pr{let z ← challenged m c b i r}[missed m c b i z]

/-- Joint reading of one actual presentation. A single auxiliary
reconstruction is shared. Each local extractor gets an independent
replacement for exactly the one unused auxiliary coordinate. -/
def read (x : Base) (v : Parameters Z) (i : Fin (P+1)) :
    ProbComp (Option (Evidence (active m b x) R i)) := do
  let a ← k.draw i
  e i x.1 (x.2.1 i) (Function.update v i a) x.2.2 (sent b x).index

def evaluate (u : U) (draw : Draw) : ProbComp (Actual m b) := do
  let t ← b.coins
  let x := (u,draw.1,t)
  Sigma.mk x <$> packages (read m b e x draw.2)

variable (k) in
def original : ProbComp Base := do
  let u ← c.setup
  let s ← packages (k.params u)
  let t ← b.coins
  pure (u,s,t)

def joint : ProbComp (Actual m b) := do
  let u ← c.setup
  k.reconstructed u >>= evaluate m b e u

/-- Only the analysis uses the actual setup coins. -/
def auxiliary : ProbComp (Actual m b) := do
  let u ← c.setup
  k.installed u >>= evaluate m b e u

theorem retained :
    Sigma.fst <$> joint m c b e =ᵈ original k c b := by
  simp only [joint,Ceremony.reconstructed,evaluate,original,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun s => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (k.reconstruct u s)
    (b.coins >>= fun t => pure (u,s,t)))
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem retained_packet :
    (fun z => (z.1,sent b z.1)) <$> joint m c b e =ᵈ
      (fun x => (x,sent b x)) <$> original k c b := by
  have H := (retained m c b e).map (fun x => (x,sent b x))
  rw [Functor.map_map] at H
  exact H

theorem simulation_distance :
    Session.tv (joint m c b e) (auxiliary m c b e) ≤ k.fee c.setup := by
  have H := Session.weighted c.setup c.setup
    (fun u => k.reconstructed u >>= evaluate m b e u)
    (fun u => k.installed u >>= evaluate m b e u)
    (fun u => Session.tv (k.reconstructed u) (k.installed u))
    (fun _ _ => Session.postprocess _ _ _)
  rw [Session.same,zero_add] at H
  exact H

end Socket.Credential.Disclosure.Abstract.Selected
