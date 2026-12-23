import CredProofs.Schemes.Date

/-! §VII.A, App. C. Two ordered coefficients. See Evidence/Provenance.tsv for the source and changes. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes.Pseudonym
open CredProofs.Primitives
noncomputable section

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
/-- §VII.A, App. C, Two ordered coefficients · Open. -/
abbrev Open (F : Type) := Fin 2 → F × F

/-- §VII.A, App. C, Two ordered coefficients · project. -/
def project {n : Nat} (C : Fin n → G) (date : Fin n) (atPM : Fin 2 → Fin n) :=
  (C date,C ∘ atPM)

/-- §VII.A, App. C, Pedersen coordinates and the polynomial value at the registered scope. -/
def image (g h scope : G) (z : F) (a : Open F) : (Fin 2 → G) × G :=
  (fun i => (a i).1 • g + (a i).2 • h, ((a 0).1 + z * (a 1).1) • scope)

/-- §VII.A, App. C, Two ordered coefficients · respond. -/
def respond (a w : Open F) (c : F) : F × Open F := (c,a + c • w)

/-- §VII.A, App. C, recover the first message from the response and challenge. -/
def first (g h scope : G) (z : F) (D : Fin 2 → G) (nym : G) (p : F × Open F) :=
  image g h scope z p.2 - p.1 • (D,nym)

/-- §VII.A, App. C, ordered logical challenge fields before serialization. -/
def payload {C D N : Type} (ctx : C) (digest : D) (nonce : N)
    (g h scope : G) (z : F) (points : Fin 2 → G) (nym : G) (p : F × Open F) :=
  (ctx,digest,nonce,points,nym,first g h scope z points nym p)

/-- §VII.A, App. C, public scope and pseudonym guards. -/
def valid (scope base nym : G) : Prop :=
  scope ≠ 0 ∧ base ≠ 0 ∧ nym ≠ 0 ∧ nym ≠ base

/-- §VII.A, App. C, Two ordered coefficients · accepts. -/
def accepts {W : Type} (decode : W → F) (word : W) (g h scope base : G)
    (z : F) (D : Fin 2 → G) (nym : G) (p : F × Open F) : Prop :=
  valid scope base nym ∧ (first g h scope z D nym p).2 ≠ 0 ∧ p.1 = decode word

/-- §VII.A, App. C, use the two challenges of the original and the compatible sibling. -/
def recover (p q : F × Open F) : Open F := (p.1 - q.1)⁻¹ • (p.2 - q.2)

/-- §VII.A, App. C, Two ordered coefficients · both. -/
def both [DecidableEq F] {n : Nat} (lo hi : Nat) (a b : Date.Transcript F G n)
    (p q : F × Open F) := (Date.read lo hi a b,recover p q)

/-- §VII.A, App. C, slot agreement even on the overlapping layout. -/
def shared {n : Nat} (slot : Fin n) (ix : Fin 2 → Fin n) (d : F × F) (v : Open F) :
    Prop := ∀ i, ix i = slot → v i = d

/-- §VII.A, App. C, Two ordered coefficients · nym. -/
def nym (z : F) (scope : G) (m : Fin 6 → F) : G := (m 2 + z * m 1) • scope

/-- §VII.A, App. C, Two ordered coefficients · matched. -/
def matched (eligible : (Fin 6 → F) → Prop) (z : F) (scope : G)
    (m u : Fin 6 → F) : Prop :=
  eligible m ∧ eligible u ∧ m 0 = u 0 ∧ nym z scope m = nym z scope u

/-- §VII.A, App. C, Two ordered coefficients · change. -/
def change (z date : F) (m : Fin 6 → F) : Fin 6 → F :=
  Function.update (Function.update m 1 date) 2 (m 2 + z * (m 1-date))

end
end CredProofs.Schemes.Pseudonym
