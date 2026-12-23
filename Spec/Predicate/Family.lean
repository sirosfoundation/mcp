import Spec.Credential.Core

namespace Spec
open OracleComp OracleSpec ENNReal

structure PredicateInput (G Context Public : Type) (L N k : Nat) where
  positions : Fin k → Fin L
  selected : Fin k → G
  input : Public
  context : Context × (Fin N → G)

abbrev Evidence (F R B : Type) (k : Nat) := (Fin k → F × R) × B

structure Family (F R U G Context : Type) (L N P : Nat) where
  width : Fin P → Nat
  Public : Fin P → Type
  Aux : Fin P → Type
  Setup : Fin P → Type
  Proof : Fin P → Type
  predicate : ∀ j, (Fin (width j) → Fin L) → Public j → List F → Aux j → Prop
  method : ∀ j, Method U (Setup j) (PredicateInput G Context (Public j) L N (width j))
    (Proof j) (Evidence F R (Aux j) (width j))

variable {F R U G Context : Type} {L N P : Nat}
variable (f : Family F R U G Context L N P)

/-- Each ordered projection is injective. Different projections may overlap. -/
structure Request where
  context : Context
  disclosed : List (Fin L × F)
  committed : Fin N → Fin L
  pick : ∀ j, Fin (f.width j) → Fin N
  input : ∀ j, f.Public j
  unique : Function.Injective committed
  distinct : (disclosed.map Prod.fst).Nodup
  disjoint : (disclosed.map Prod.fst).Disjoint (List.ofFn committed)
  subset : ∀ j, Function.Injective (pick j)

def Family.localRelation (c : Commitment F R U G) (j : Fin P) (u : U)
    (x : PredicateInput G Context (f.Public j) L N (f.width j))
    (w : Evidence F R (f.Aux j) (f.width j)) : Prop :=
  (∀ i, x.selected i = c.apply u (w.1 i).1 (w.1 i).2) ∧
    f.predicate j x.positions x.input (List.ofFn fun i => (w.1 i).1) w.2

abbrev Family.Policies := ∀ j, Policy U (f.Setup j)
    (PredicateInput G Context (f.Public j) L N (f.width j)) (f.Proof j)
    (Evidence F R (f.Aux j) (f.width j))

noncomputable def Family.member (c : Commitment F R U G) (a : f.Policies) (j : Fin P) :=
  (f.method j).system (f.localRelation c j) (a j)

def Request.core {K : Type} (r : Request f) (pk : K) (v : Fin N → G) :
    CoreInput F G Context K L N := ⟨pk,r.disclosed,r.committed,r.context,v⟩

def Request.inputAt (r : Request f) (v : Fin N → G) (j : Fin P) :
    PredicateInput G Context (f.Public j) L N (f.width j) :=
  ⟨r.committed ∘ r.pick j, v ∘ r.pick j, r.input j, r.context, v⟩

def Claim (c : Core F R U G Context L N) (r : Request f) (pk : c.Key)
    (m : Fin L → F) (a : c.Auth) (aux : ∀ j, f.Aux j) : Prop :=
  c.verify pk m a ∧ (∀ x ∈ r.disclosed, m x.1 = x.2) ∧
    ∀ j, f.predicate j (r.committed ∘ r.pick j) (r.input j)
      (List.ofFn (m ∘ r.committed ∘ r.pick j)) (aux j)
end Spec
