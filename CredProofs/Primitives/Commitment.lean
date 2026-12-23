import CredProofs.Foundations.Law

/-! §II.A and IV.D. The public parameter is itself part of the view. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Primitives

/-- §II.A, commitment vocabulary and actual sampling operations. -/
structure Commitment where
  Message : Type
  Coin : Type
  Parameter : Type
  Word : Type
  setup : Law Parameter
  fresh : Law Coin
  commit : Parameter → Message → Coin → Word

namespace Commitment
variable (c : Commitment)

/-- §II.A, a claimed value and an opening coin. -/
abbrev Opening := c.Message × c.Coin

/-- §II.A, binding compares messages. Blinders need not coincide. -/
def conflict (u : c.Parameter) (z : c.Opening × c.Opening) : Prop :=
  z.1.1 ≠ z.2.1 ∧ c.commit u z.1.1 z.1.2 = c.commit u z.2.1 z.2.2

/-- §II.A, a public binding client may fail to supply evidence. -/
abbrev Client := c.Parameter → Law (Option (c.Opening × c.Opening))

/-- §II.A, one test on a single returned pair, with the original setup law. -/
noncomputable def advantage (a : c.Client) : Cost :=
  probability (do
    let u ← c.setup
    return (u, ← a u)) (fun z => succeeds (c.conflict z.1) z.2)

/-- §II.A, binding for the class used by the actual reduction. -/
def Binding (admissible : c.Client → Prop) (β : Cost) : Prop :=
  ∀ a, admissible a → c.advantage a ≤ β

/-- §II.A, hiding at every supported public parameter. -/
def PerfectHiding : Prop :=
  ∀ u, possible c.setup u → ∀ v w,
    sameLaw (c.commit u v <$> c.fresh) (c.commit u w <$> c.fresh)

/-- §IV.D, eq:hiding. Keep u visible in this single-slot law. -/
def visible (v : c.Message) : Law (c.Parameter × c.Word) := do
  let u ← c.setup
  return (u, c.commit u v (← c.fresh))

/-- §IV.D, eq:hiding, equality with setup visible. -/
def PublicHiding : Prop := ∀ v w, sameLaw (c.visible v) (c.visible w)

/-- §III.C, App. B.A. This stronger algebraic property is used only when
    a conclusion requires identical randomness at equal values. -/
def BlinderInjective (u : c.Parameter) : Prop :=
  ∀ v, Function.Injective (c.commit u v)

/-- §II.A, the holder makes a fresh independent draw at each slot. -/
def tape (N : Nat) : Law (Fin N → c.Coin) := ProbComp.sampleIID N c.fresh

end Commitment
end CredProofs.Primitives
