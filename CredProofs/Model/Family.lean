import CredProofs.Primitives.Authentication
import CredProofs.Primitives.Commitment
import CredProofs.Primitives.Noninteractive

/-! §§II.A, III.B and App. B.A. The suite has no key or credential parameter. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Primitives

/-- §III, fixed vector width L and number of commitment slots N.
    Each member fixes its own arity, public-input and auxiliary types. -/
structure Family (c : Commitment) (L N : Nat) where
  Context : Type
  count : Nat
  member : Fin count → Predicate c.Message Context L

namespace Family
variable {c : Commitment} {L N : Nat} (f : Family c L N)

/-- §III, the request before the issuer identifier is attached. -/
structure Request where
  disclosed : List (Fin L × c.Message)
  positions : Fin N → Fin L
  context : f.Context
  slots : (i : Fin f.count) → Fin (f.member i).arity → Fin N
  input : (i : Fin f.count) → (f.member i).Input

/-- §III.B, recover the ordered signed positions Iᵢ = J[Sᵢ]. -/
def selected (q : f.Request) (i : Fin f.count) : Fin (f.member i).arity → Fin L :=
  q.positions ∘ q.slots i

/-- App. B.A, distinctness holds within a member, with no cross-member restriction. -/
def WellFormed (q : f.Request) : Prop :=
  (q.disclosed.map Prod.fst).Nodup ∧ Function.Injective q.positions ∧
  (∀ j, q.positions j ∉ q.disclosed.map Prod.fst) ∧
  ∀ i, Function.Injective (q.slots i) ∧
    (f.member i).supported (f.selected q i) (q.input i) q.context

/-- §III.B, the public input of one member includes the whole commitment vector. -/
structure LocalInput (i : Fin f.count) where
  indices : Fin (f.member i).arity → Fin L
  chosen : Fin (f.member i).arity → c.Word
  argument : (f.member i).Input
  context : f.Context
  all : Fin N → c.Word

/-- §III.B, only the selected opening data and that member's auxiliary witness. -/
structure LocalWitness (i : Fin f.count) where
  values : Fin (f.member i).arity → c.Message
  coins : Fin (f.member i).arity → c.Coin
  auxiliary : (f.member i).Auxiliary

/-- §III.B, generation of the member's public data by the verifier. -/
def project (q : f.Request) (C : Fin N → c.Word) (i : Fin f.count) : f.LocalInput i :=
  ⟨f.selected q i, C ∘ q.slots i, q.input i, q.context, C⟩

/-- §III.B, eq:predicate, the predicate and its actual local openings. -/
def localRelation (u : c.Parameter) (i : Fin f.count)
    (x : f.LocalInput i) (w : f.LocalWitness i) : Prop :=
  (f.member i).holds x.indices x.argument w.values w.auxiliary ∧
  ∀ h, x.chosen h = c.commit u (w.values h) (w.coins h)

/-- §III.B, the suite is jointly qualified on the public question and vector. -/
abbrev Input := f.Request × (Fin N → c.Word)

/-- §III.B, one witness per proof occurrence, with independent auxiliary types. -/
abbrev Witness := (i : Fin f.count) → f.LocalWitness i

/-- §III.B, conjunction over the ordered roles, evaluated without authentication. -/
def relation (u : c.Parameter) (x : f.Input) (w : f.Witness) : Prop :=
  ∀ i, f.localRelation u i (f.project x.1 x.2 i) (w i)

/-- §III.B, a member proof system has no private issuer verification input. -/
abbrev MemberSystem (i : Fin f.count) :=
  System c.Parameter Unit (f.LocalInput i) (f.LocalWitness i)

/-- §III.B, member interfaces can have distinct parameter and proof types. -/
abbrev Members := (i : Fin f.count) → f.MemberSystem i

/-- §III.B, the suite view used when a joint guarantee is available. -/
abbrev Protocol := System c.Parameter Unit f.Input f.Witness

end Family
end CredProofs.Model
