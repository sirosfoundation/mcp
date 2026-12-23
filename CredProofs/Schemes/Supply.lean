import CredProofs.Schemes.BBS
import CredProofs.Schemes.PS

/-! §VII.B, App. D. Distinguish the three key sampling laws from the
    independent one-time auxiliary request of the BBS reporter. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII.B, all point masses on a finite sample space are equal. -/
def uniform {X : Type} [Fintype X] (p : Law X) : Prop :=
  ∀ x, probability p (· = x) = (Fintype.card X : Cost)⁻¹

/-- §VII.B, S16. The reference law before conditioning all seven coordinates.
    It is used only when comparing conventions. -/
def PS.unrestricted {F : Type} (p : Law F) : Law (F × (Fin 6 → F)) := do
  let x ← p
  let y ← independent 6 (X := fun _ => F) (fun _ => p)
  return (x,y)

/-- §VII.B, S16. One exceptional event for the whole issuer vector. -/
def PS.keyFee (r : Nat) : Cost := 1 - (1 - (r : Cost)⁻¹)^7

namespace BBS

/-- §VII.B, S17. One vector distribution and one private provider call.
    The public enrollment strategy has no field for its response. -/
structure Auxiliary (F G : Type) where
  vector : Law (Fin 6 → F)
  admitted : (Fin 6 → F) → Prop
  numerator : (Fin 6 → F) → G
  sign : (Fin 6 → F) → Law (Option (G × F))

variable {F G : Type} (b : Auxiliary F G)

/-- App. D.E, S17. The three contractual premises. Refusal is assessed on that
    vector. A maximum atom controls equality with an independent candidate. -/
def Auxiliary.eligible [Zero G] (r : Nat) : Prop :=
  (∀ m, possible b.vector m → b.admitted m ∧ b.numerator m ≠ 0) ∧
  (∀ m, possible b.vector m → probability (b.sign m) (· = none) ≤ 2 / r) ∧
  ∀ m, probability b.vector (· = m) ≤ (r : Cost)⁻¹

/-- App. D.E, the analysis-only branch on a candidate from the real prefix.
    If no candidate was recovered, only the signer can stop this branch. -/
def Auxiliary.bad (prior : Law (Option (Fin 6 → F))) : Cost :=
  probability (do
    let m ← b.vector
    let sig ← b.sign m
    return (m,sig,← prior)) (fun z => z.2.1 = none ∨ z.2.2 = some z.1)

/-- App. D.E, S17. The provider retains the oldest successful row. Only the
    internal simulation receives the derived pair. No signature or extra
    row is delivered as an entitled issuance. -/
def Auxiliary.report [Sub G] [SMul F G] {Result : Type}
    (service : (G × G) → Law Result) :
    Law (Option Result × List (Fin 6 → F)) := do
  let m ← b.vector
  let some sig ← b.sign m | return (none,[])
  return (some (← service (linked b.numerator m sig)),[m])

/-- §VII.B, S17. Use the free fourth coordinate and choose the disclosure
    between zero and one to avoid a zero numerator. -/
def selected {F G : Type} [Field F] [Zero G] [DecidableEq G]
    (B : (Fin 6 → F) → G) (u : F) : Fin 6 → F :=
  let v := fun d : F => ![d,1,1,u,0,0]
  if B (v 0) = 0 then v 1 else v 0

/-- App. D.E, the overlapping service admits exactly the two nonzero seeds
    for this extra signing call. No date display is requested. -/
def supply {F G : Type} [Field F] [DecidableEq F] [Zero G] [DecidableEq G] [SMul F G]
    (d : Law F) (B : (Fin 6 → F) → G) (x : F) : Auxiliary F G where
  vector := selected B <$> d
  admitted m := m 1 ≠ 0 ∧ m 2 ≠ 0
  numerator := B
  sign := draw d B x

end BBS
end
end CredProofs.Schemes
