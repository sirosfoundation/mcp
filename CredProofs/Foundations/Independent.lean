import CredProofs.Foundations.Law

namespace CredProofs

/-- §II.C, draw each occurrence separately, in list order.
    Outputs can have different types. The empty family has one outcome. -/
def independent : (n : Nat) → {X : Fin n → Type} →
    ((i : Fin n) → Law (X i)) → Law ((i : Fin n) → X i)
  | 0, _, _ => pure (fun i => Fin.elim0 i)
  | n+1, X, draw => do
    let x ← draw 0
    let xs ← independent n (X := fun i => X i.succ) (fun i => draw i.succ)
    return Fin.cases (motive := X) x xs

end CredProofs
