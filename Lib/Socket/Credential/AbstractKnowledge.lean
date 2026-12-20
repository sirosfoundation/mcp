-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractAssembly

/-! # Projected knowledge for a sampled commitment setup

Public parameters are sampled before the prover chooses the public key,
commitments and all proof objects. Project the same public parameters and
tape into each local experiment. A reader has the prover's tape and public
parameters only. Its local theorem must hold with precisely this auxiliary
information. The binding client is given the public commitment parameters.
It samples all other public data and runs the readers itself. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context T : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)

structure Prover (U G PK T : Type) (N : ℕ) (S Y : Fin (P+1) → Type) where
  coins : ProbComp T
  prove : U → (∀ i, S i) → T → PK × (Fin N → G) × (∀ i, Y i)

structure Original (U G PK T : Type) (N : ℕ) (S Y : Fin (P+1) → Type) where
  common : U
  params : ∀ i, S i
  tape : T
  key : PK
  vector : Fin N → G
  proofs : ∀ i, Y i

abbrev Reader (R U T : Type) (S : Fin (P+1) → Type) (i : Fin (P+1)) :=
  U → (∀ j, S j) → T → ProbComp (Option (Evidence X R i))

abbrev Readers (R U T : Type) (S : Fin (P+1) → Type) :=
  ∀ i, Reader X R U T S i

variable (b : Prover U G PK T N S Y) (e : Readers X R U T S)
local notation "Base" => Original U G PK T N S Y

def originalAt (u : U) : ProbComp Base := do
  let s ← packages (d.params u)
  let t ← b.coins
  let out := b.prove u s t
  pure ⟨u,s,t,out.1,out.2.1,out.2.2⟩

def original : ProbComp Base := c.setup >>= originalAt X d b

def reads (z : Base) (i : Fin (P+1)) := e i z.common z.params z.tape

def joint : ProbComp (Base × Readings X R) := do
  let z ← original X c d b
  Prod.mk z <$> packages (reads X e z)

def trial (i : Fin (P+1)) (r : Reader X R U T S i) := do
  let z ← original X c d b
  Prod.mk z <$> r z.common z.params z.tape

def verifiesOne (z : Base) (i : Fin (P+1)) :=
  checks X d z.common z.key i (z.params i) z.vector (z.proofs i)

def accepts (z : Base) :=
  accepted X d z.common z.key (z.vector,zip z.params z.proofs)

def Miss (i : Fin (P+1)) (z : Base) (out : Option (Evidence X R i)) :=
  verifiesOne X d z i ∧ ¬ Correct X c z.common z.key z.vector i out

noncomputable def error (i : Fin (P+1)) (r : Reader X R U T S i) : ℝ≥0∞ :=
  Pr{let z ← trial X c d b i r}[Miss X c d i z.1 z.2]

theorem original_law :
    Prod.fst <$> joint X c d b e =ᵈ original X c d b := by
  rw [joint,map_bind]
  refine EvalDistEq.trans (my := original X c d b >>= pure) ?_ (by simp)
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  simp only [Function.comp_def]
  exact EvalDistEq.bind_const _ _

theorem projection (i : Fin (P+1)) :
    (fun z => (z.1,z.2 i)) <$> joint X c d b e =ᵈ trial X c d b i (e i) := by
  rw [joint,map_bind,trial]
  refine EvalDistEq.bind_right _ fun z => ?_
  have h := (packages_marginal (reads X e z) i).map (Prod.mk z)
  rw [Functor.map_map] at h ⊢
  exact h

variable [DecidableEq F]

/-- The binding challenger supplies its sampled public parameters.
The client generates auxiliary setup and coins itself and returns a
single pair of openings with unequal messages if it finds one. -/
def client (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let s ← packages (d.params u)
  let t ← b.coins
  compareOpenings X <$> packages (fun i => e i u s t)

noncomputable def bindingAdvantage : ℝ≥0∞ :=
  Pr{let z ← (c.setup >>= fun u => Prod.mk u <$> client X d b e u)}[Win c z.1 z.2]

theorem binding_law :
    (fun z => (z.1.common,compareOpenings X z.2)) <$> joint X c d b e =
      (c.setup >>= fun u => Prod.mk u <$> client X d b e u) := by
  simp only [joint,original,originalAt,client,bind_assoc,map_bind,pure_bind,Functor.map_map]
  rfl

theorem knowledge :
    (Prod.fst <$> joint X c d b e =ᵈ original X c d b) ∧
    Pr{let z ← joint X c d b e}[accepts X d z.1 ∧
      ¬ Returned X c z.1.common z.1.key z.1.vector z.2] ≤
      (∑ i, error X c d b i (e i)) + bindingAdvantage X c d b e := by
  refine ⟨original_law X c d b e,?_⟩
  have anyFailed : Pr{let z ← joint X c d b e}[∃ i, Miss X c d i z.1 (z.2 i)] ≤
      ∑ i, error X c d b i (e i) := by
    refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    unfold error
    rw [← (projection X c d b e i).prEvent_eq,prEvent_map]
  unfold bindingAdvantage
  rw [← binding_law X c d b e,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add anyFailed le_rfl))
  rintro ⟨z,r⟩ ⟨ok,fail⟩
  by_cases all : ∀ i, Correct X c z.common z.key z.vector i (r i)
  · exact Or.inr ((recover_or_binding X c _ _ _ r all).resolve_left fail)
  · push Not at all
    obtain ⟨i,h⟩ := all
    exact Or.inl ⟨i,ok i,h⟩

end Socket.Credential.Disclosure.Abstract
