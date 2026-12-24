import CredProofs.Schemes.Allowances
import CredProofs.Schemes.Common

/-! §VII.B–C, App. D.E. Registration is a collection of operations.
    Each concrete registration has a separate decomposition goal. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII.B–C. A profile either has no extra row or draws one candidate
    before its signing attempt. The two local fees concern only the
    candidate and that attempt, before any presentation or replay. -/
structure Provider (K I Row Out Sig Aux : Type) : Type 1 where
  fits : Profile → Prop
  order : Nat
  publish : K → I
  sign : K → Row → Law (Option Sig)
  ready : Law Bool
  auxiliary : K → Law (Option (Option Row × Aux))
  supplied : K → Nat → (Row → Prop) → Prop
  tests : K → List Row → Out → Fin 5 → Prop

/-- §VII.B–C, app:after-shows. Decompose the optional older issuer call.
    The concrete registrations discharge this condition in the proof layer. -/
def Provider.Decomposes {K I Row Out Sig Aux : Type} (rule : Provider K I Row Out Sig Aux) :
    Prop :=
  ∀ p k r adm, rule.fits p → (p = Profile.bbs → rule.supplied k r adm) →
    (∃ d, rule.auxiliary k = pure (some (none,d))) ∨
    (p = Profile.bbs ∧ ∃ (M : Type) (ticket : Law M)
      (attempt : M → Law (Option (Option Row × Aux))) (hit : Out → M → Prop),
      rule.auxiliary k = (ticket >>= attempt) ∧
      (∀ m, possible ticket m → probability (attempt m) (· = none) ≤ 2 / (r : Cost)) ∧
      (∀ out, probability ticket (hit out) ≤ (r : Cost)⁻¹) ∧
      ∀ m, possible ticket m → ∀ row d, possible (attempt m) (some (row,d)) →
        ∀ log out, ¬hit out m → Alternatives.bundled (rule.tests k log out) →
          Alternatives.bundled (rule.tests k (row.toList ++ log) out))

/-- §VII.C. All five tests score the same report. -/
def Provider.win {K I Row Out Sig Aux : Type} (rule : Provider K I Row Out Sig Aux)
    (k : K) (log : List Row) (out : Out) : Prop :=
  Alternatives.bundled (rule.tests k log out)

end
end CredProofs.Schemes
