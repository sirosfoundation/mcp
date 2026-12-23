import CredProofs.Foundations.Law

/-! §§IV.C and V.D. A bounded interactive client receives each answer
    before choosing its next action. Refusals count as answers. -/
namespace CredProofs

/-- §IV.C, a finite client with at most n calls and randomized continuations. -/
def Client (Q R X : Type) : Nat → Type
  | 0 => X
  | n+1 => X ⊕ Q × (R → Law (Client Q R X n))

/-- §IV.C, interpret a client, carrying private state outside the continuation. -/
def interact {Q R X S : Type} (step : S → Q → Law (R × S)) :
    (n : Nat) → S → Law (Client Q R X n) → Law (X × S)
  | 0, s, p => (fun x => (x,s)) <$> p
  | n+1, s, p => do
    match ← p with
    | .inl x => return (x,s)
    | .inr (q,next) =>
      let y ← step s q
      interact step n y.2 (next y.1)

end CredProofs
