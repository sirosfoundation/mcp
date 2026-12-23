/-!
A family of native readers. No issuer, group, Fiat–Shamir encoding or replay
algorithm occurs here. The first transcript belongs to the original packet.
-/
namespace Spec.Native

structure Ports (n : Nat) where
  Statement : Fin n → Type
  Proof : Fin n → Type
  Result : Fin n → Type
  compatible : ∀ i, Statement i → Proof i → Proof i → Prop
  read : ∀ i, Statement i → Proof i → Proof i → Result i
  valid : ∀ i, Statement i → Result i → Prop

variable {n : Nat} (p : Ports n)

def Ports.Qualified : Prop :=
  ∀ i s a b, p.compatible i s a b → p.valid i s (p.read i s a b)

/-- Joint qualification is available directly, even for a non-product reader. -/
structure Joint (Q B : Type) where
  view : Q → ∀ i, p.Statement i
  evidence : Q → B → Prop
  read : Q → B → ∀ i, p.Result i

variable {Q B : Type}
def Joint.Qualified (j : Joint p Q B) : Prop :=
  ∀ q b, j.evidence q b → ∀ i, p.valid i (j.view q i) (j.read q b i)

/-- Only needed to derive a joint certificate from per-member ones. -/
structure Split (Q B : Type) where
  first : Q → ∀ i, p.Proof i
  sibling : B → ∀ i, p.Proof i

def Split.Matches (s : Split p Q B) (j : Joint p Q B) : Prop :=
  (∀ q b, j.evidence q b → ∀ i,
    p.compatible i (j.view q i) (s.first q i) (s.sibling b i)) ∧
  ∀ q b i, j.read q b i = p.read i (j.view q i) (s.first q i) (s.sibling b i)

/-- Lift a compatible evidence relation to a decorated proof format. -/
structure Decoration where
  Proof : Fin n → Type
  strip : ∀ i, Proof i → p.Proof i
  compatible : ∀ i, p.Statement i → Proof i → Proof i → Prop

def Decoration.Respects (a : Decoration p) : Prop :=
  ∀ i s x y, a.compatible i s x y → p.compatible i s (a.strip i x) (a.strip i y)

def Decoration.Qualified (a : Decoration p) : Prop :=
  ∀ i s x y, a.compatible i s x y →
    p.valid i s (p.read i s (a.strip i x) (a.strip i y))

end Spec.Native
