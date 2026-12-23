import CredProofs.Schemes.Transcripts
import CredProofs.Schemes.Supply
import CredProofs.Schemes.Allowances

/-! App. C, scoring a single honest attempt. Each tag is used once
    starting empty. Draw its uniform reply in advance. A verifier read
    must recover the same address. This marginal is only for success,
    not an observation model for privacy or for previously occupied tables. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes.Honest
noncomputable section

/-- App. C.A, 384-bit scalar challenge word before reduction modulo the order. -/
abbrev Word := Fin (2^192 * 2^192)

/-- App. C.A, the challenge word is sampled before any support test. -/
def word : Law Word := ProbComp.uniformFin (2^192 * 2^192-1)

/-- App. C.A, scalar decoding at a typed logical address. -/
def decode {F : Type} [Field F] (w : Word) : F := w.val

/-- App. C.B–C, the only two honest layouts here. -/
abbrev width (pm : Bool) := 2 + pm.toNat

/-- App. C.B–C, offsets in the five hidden responses, before adding one. -/
def offset (pm : Bool) : Fin (width pm) → Fin 5 :=
  match pm with
  | false => ![0,1]
  | true => ![0,1,2]

/-- App. C.B–C, DATE uses the first non-disclosed coordinate. -/
def firstSlot (pm : Bool) : Fin (width pm) :=
  match pm with
  | false => 0
  | true => 0

/-- App. C.C, the two positions following DATE. Unused in the range experiment. -/
def seeds (pm : Bool) : Fin 2 → Fin (width pm) :=
  match pm with
  | true => ![1,2]
  | false => ![0,1]

/-- App. C.B–C, the scalar, nonzero-scalar and nonce laws are fixed in advance. -/
structure Coins (F N : Type) [Field F] where
  field : Law F
  units : Law Fˣ
  nonce : Law N

/-- App. C.A–C, public request and registered parameters for both predicates.
    The digest callback closes over the issuer context. -/
structure Request (F G N D : Type) (pm : Bool) where
  g : G
  h : G
  scope : G
  base : G
  z : F
  lo : Nat
  hi : Nat
  digits : Nat
  digest : N → F → (Fin (width pm) → G) → D

/-- App. C.A, pairing equations used by both public verifiers. -/
def bilinear {F G H T : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H] [AddCommGroup T] [Module F T]
    (e : G → H → T) : Prop :=
  (∀ a b c, e a (b+c) = e a b + e a c) ∧
  (∀ a b (x : F), e (x • a) b = x • e a b ∧ e a (x • b) = x • e a b)

/-- App. C.A, deterministic outcome of one wallet tape including refusal.
    Only the conjunction is scored, so unreleased checks do not count. -/
structure Status where
  released : Prop
  verified : Prop

/-- App. C.B–C, the singleton issuance requirement and the check refer to
    this draw. An issuing refusal has neither a nonce nor a presentation. -/
abbrev Trial (S N : Type) := List ((Fin 6 → Nat) × S) × Option (N × Status)

/-- App. C.B–C, success does not condition away a failed signing request. -/
def success {S N : Type} (m : Fin 6 → Nat) (z : Trial S N) : Prop :=
  ∃ sig n y, z.1 = [(m,sig)] ∧ z.2 = some (n,y) ∧ y.released ∧ y.verified

/-- App. C.B–C, issue exactly once before the presentation. -/
def attempt {S N : Type} (m : Fin 6 → Nat) (sign : Law (Option S))
    (nonce : Law N) (wallet : S → N → Law Status) : Law (Trial S N) := do
  let some a ← sign | return ([],none)
  let n ← nonce
  return ([(m,a)],some (n,← wallet a n))

variable {F G N D : Type} [Field F] [AddCommGroup G] [Module F G] {pm : Bool}

/-- App. C.C, two fresh independent opening masks. -/
def masks (f : Law F) : Law (Pseudonym.Open F) :=
  independent 2 (X := fun _ => F × F) (fun _ => do return (← f,← f))

/-- App. C.A, n independent field elements. -/
def vector (f : Law F) (n : Nat) : Law (Fin n → F) :=
  independent n (X := fun _ => F) (fun _ => f)

/-- App. C.B–C, typed encoded vector after the common input is selected. -/
def encode (F : Type) [Field F] (m : Fin 6 → Nat) : Fin 6 → F := fun i => m i

/-- App. C.B–C, input, nondegeneracy and the actual interval for this request. -/
def Request.eligible (u : Request F G N D pm) (m : Fin 6 → Nat) : Prop :=
  let v := encode F m
  (if pm then separateInput m ∧ v 2 ≠ 0 ∧ v 3 ≠ 0 ∧ v 2 ≠ v 3 ∧
      Pseudonym.valid u.scope u.base ((v 2 + u.z*v 3) • u.scope)
    else rangeInput m ∧ u.lo = 0 ∧ u.hi = 40176) ∧
  u.g ≠ 0 ∧ u.h ≠ 0 ∧ (∀ y : G, ∃ a : F, a • u.h = y) ∧
  u.lo < u.hi ∧ u.hi < 2^32 ∧ u.lo ≤ m 1 ∧ m 1 ≤ u.hi ∧
  u.digits+1 = Nat.size (u.hi-u.lo) ∧
  (Date.weights u.digits (u.hi-u.lo) (Fin.last u.digits) : F) ≠ 0

/-- App. C.A, make a single front for the core and its predicate(s). -/
def Request.front (u : Request F G N D pm) (n : N) (v : Fin 6 → F) (ρ : Fin (width pm) → F) :=
  makeFront (fun _ => u.digest) () n (v 0)
    (Relations.commitments u.g u.h (fun i => (offset pm i).succ) v ρ)

/-- App. C.A, DATE and optional PM recompute the requested native addresses
    on the same front. The mask refusal counts even on an otherwise
    valid tape. Mask sampling in the range-only case is immaterial. -/
def Request.predicates (u : Request F G N D pm) (d : Coins F N)
    (m : Fin 6 → Nat) (n : N) (ρ : Fin (width pm) → F) : Law Status := do
  let v := encode F m
  let f := u.front n v ρ
  let C := f.commitments
  let i := firstSlot pm
  let initial ← vector d.field u.digits
  let random ← independent (u.digits+1) (X := fun _ => F × F × F)
    (fun _ => do return (← d.field,← d.field,← d.field))
  let a := Date.make u.g u.h u.lo u.hi (m 1) (ρ i) initial random
  let address := Date.payload f.context f.digest n u.lo u.hi (C i) u.g u.h
  let w ← word
  let dateOK := Date.accepts u.lo u.hi (C i) u.g decode w (a (decode w)) ∧
    address (a 0) = address (a (decode w))
  if !pm then return ⟨True,dateOK⟩
  let coins ← masks d.field
  let b ← word
  let sel := seeds pm
  let witness := fun j => (v (offset pm (sel j)).succ,ρ (sel j))
  let nym := (Pseudonym.image u.g u.h u.scope u.z witness).2
  let respond := Pseudonym.respond coins witness
  let addr := Pseudonym.payload f.context f.digest n u.g u.h u.scope u.z (C ∘ sel) nym
  return ⟨(Pseudonym.image u.g u.h u.scope u.z coins).2 ≠ 0,
    dateOK ∧ addr (respond 0) = addr (respond (decode b)) ∧
    Pseudonym.accepts decode b u.g u.h u.scope u.base u.z (C ∘ sel) nym (respond (decode b))⟩

end
end CredProofs.Schemes.Honest
