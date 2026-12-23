import CredProofs.Schemes.Separate
import CredProofs.Schemes.Layouts

/-! §VII. Logical fields before serialization. The context carries the registered
    constants and ordered maps. No assertion about a physical hash function. -/
namespace CredProofs.Schemes
open Primitives
noncomputable section

/-- §VII.A, one disclosure, selected commitments, fresh nonce and derived digest. -/
structure Front (K N D F G : Type) (n : Nat) where
  context : K
  nonce : N
  digest : D
  disclosed : F
  commitments : Fin n → G

/-- §VII.B, recompute at the chosen issuer, after drawing the common commitments.
    A supplied digest is the special case of a constant callback. -/
def makeFront {K N D F G : Type} {n : Nat} (derive : K → N → F → (Fin n → G) → D)
    (k : K) (nonce : N) (d : F) (C : Fin n → G) : Front K N D F G n :=
  ⟨k,nonce,derive k nonce d C,d,C⟩

/-- §VII.A–B, injective logical tags. The first summand has core-specific
    structure. The two native predicate payloads have separate roles. -/
abbrev PublicAddress (Core DatePayload PmPayload : Type) :=
  Core ⊕ DatePayload ⊕ PmPayload

/-- §VII.D, the two distinct keyed challenges include the same public front. -/
abbrev KeyedAddress (Head First G DatePayload PmPayload : Type) :=
  -- In order, holder, validity, DATE and polynomial pseudonym.
  (Head × G) ⊕ (Head × First) ⊕ DatePayload ⊕ PmPayload

/-- §VII.A, credential proof, DATE and optional pseudonym. The range-only
    profile uses Unit for the extra response. Phase-one notices carry words too. -/
structure Packet (Head Proof DateProof Extra : Type) where
  front : Head
  core : Proof
  date : DateProof
  extra : Extra

/-- §VII.B, the additional pseudonym packet carries its scoped point and proof. -/
abbrev Nym (F G : Type) := G × F × Pseudonym.Open F

variable {F G H T : Type} [Field F] [AddCommGroup G] [Module F G]
  [AddCommGroup H] [Module F H] [AddCommGroup T] [Module F T] {n : Nat}

namespace PS

/-- §B.A, response to one challenge over the six signed scalars, rerandomization
    offset and the openings in commitment order. -/
abbrev Response (F : Type) (n : Nat) := (Fin 6 → F) × F × (Fin n → F)

/-- §B.A, linear representation of the randomized signature and commitments. -/
def image (pair : G → H → T) (base : H) (pk : H × (Fin 6 → H))
    (g h a : G) (pos : Fin n → Fin 6) (w : Response F n) :=
  (pair a (∑ j, w.1 j • pk.2 j) + w.2.1 • pair a base,
    w.1 0,Relations.commitments g h pos w.1 w.2.2)

/-- §B.A, verifier first message. The disclosure is at position zero. -/
def reconstruct (pair : G → H → T) (base : H) (pk : H × (Fin 6 → H))
    (g h a b : G) (pos : Fin n → Fin 6) (d : F) (C : Fin n → G)
    (c : F) (z : Response F n) :=
  image pair base pk g h a pos z - c • (pair b base - pair a pk.1,d,C)

/-- §B.A, public point check and challenge comparison after recomputation. -/
def accepts {W : Type} (decode : W → F) (a : G) (c : F) (w : W) : Prop :=
  a ≠ 0 ∧ c = decode w

end PS
namespace BBS

/-- §B.A, fresh-exponent credential, five hidden positions, n committed slots. -/
abbrev Response (F : Type) (n : Nat) := F × F × F × (Fin 5 → F) × (Fin n → F)

/-- §B.A, draft-15 randomization at two nonzero scalars. -/
def points (signedPoint : G) (sig : G × F) (r₁ r₂ : Fˣ) :=
  let a := ((r₁ : F)*(r₂ : F)) • sig.1
  let d := (r₂ : F) • signedPoint
  (a,(r₁ : F) • d - sig.2 • a,d)

/-- §B.A, the response scalar of a hidden message is reused for every
    commitment to that position. The hidden index zero is signed index one. -/
def respond (mask : Response F n) (e : F) (r₁ r₂ : Fˣ) (m : Fin 5 → F)
    (ρ : Fin n → F) (c : F) : Response F n :=
  mask + c • (e,-(r₁ : F),-(r₂ : F)⁻¹,m,ρ)

/-- §B.A, the disclosed part includes the domain and position zero. -/
def reconstruct (g h disclosed : G) (Y : Fin 5 → G) (pos : Fin n → Fin 5)
    (C : Fin n → G) (a b d : G) (c : F) (z : Response F n) :=
  (c • b + z.1 • a + z.2.1 • d,
   c • disclosed + z.2.2.1 • d + ∑ i, z.2.2.2.1 i • Y i,
   fun i => z.2.2.2.1 (pos i) • g + z.2.2.2.2 i • h - c • C i)

/-- §B.A, the registered increasing slot layout fixes lengths and indices.
    Keep the nonidentity and response filters, including the challenge. -/
def checks {W : Type} (decode : W → F) (w : W) (pair : G → H → T) (pk bp : H)
    (a b d : G) (C : Fin n → G) (c : F) (z : Response F n) : Prop :=
  c = decode w ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ (∀ i, C i ≠ 0) ∧
  z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2.1 ≠ 0 ∧ (∀ i, z.2.2.2.1 i ≠ 0) ∧
  (∀ i, z.2.2.2.2 i ≠ 0) ∧ pair a pk = pair b bp

end BBS
namespace Keyed

/-- §VII.D, the validity response includes the blinded holder offset. -/
abbrev Response (F : Type) (n : Nat) :=
  F × F × F × F × (Fin 6 → F) × (Fin n → F)

/-- §VII.D, separate holder first message at the blinded point. -/
def holderFirst (holderBase blinded : G) (c z : F) :=
  z • holderBase - c • blinded

/-- §VII.D, the validity equation includes both disclosure and openings. -/
def reconstruct (constant holderBase g h : G) (Y : Fin 6 → G) (pos : Fin n → Fin 6)
    (a b d blinded : G) (disclosed : F) (C : Fin n → G) (c : F) (z : Response F n) :=
  let m := z.2.2.2.2.1
  ((-z.1) • a + z.2.1 • d, z.2.2.1 • d - (∑ j, m j • Y j) + z.2.2.2.1 • holderBase,
    m 0,Relations.commitments g h pos m z.2.2.2.2.2) -
    c • (b,constant + blinded,disclosed,C)

/-- §VII.D, acceptance also checks both transcript replies and predicate
    proofs at their respective reconstructed addresses. -/
def coreChecks {W : Type} (decode : W → F) (issuerBase holderBase issuer a b d blinded : G)
    (C : Fin n → G) (x cHolder cValidity : F) (wordHolder wordValidity : W) : Prop :=
  issuerBase ≠ holderBase ∧ Relations.sharpCheck issuerBase issuer a b x ∧
  a ≠ 0 ∧ d ≠ 0 ∧ blinded ≠ 0 ∧ (∀ i, C i ≠ 0) ∧
  cHolder = decode wordHolder ∧ cValidity = decode wordValidity

end Keyed
end
end CredProofs.Schemes
