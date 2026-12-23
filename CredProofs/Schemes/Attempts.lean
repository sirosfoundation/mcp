import CredProofs.Schemes.Readers
import CredProofs.Schemes.Allowances
import CredProofs.Schemes.Supply

/-! App. C. Success refers to one run, including the signing draw.
    The installation must identify the branch guards on the actual run. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes
open Primitives
noncomputable section

/-- App. C.B–C, BLS12-381 scalar order used for the numerical BBS allowance. -/
def scalarOrder : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- App. C.B–C, the three one-attempt experiments can have different types. -/
structure Showing where
  A : Type
  W : Type
  N : Type
  Sig : Type
  P : Type
  start : Table A W
  sign : (Fin 6 → Nat) → Law (Option Sig)
  valid : (Fin 6 → Nat) → Sig → Prop
  wallet : (Fin 6 → Nat) → Sig → N → Table A W → Law (Option P × Table A W)
  verify : N → P → Table A W → Law (Bool × Table A W)

namespace Showing
variable (s : Showing)

/-- App. C.B–C, the registration is fixed before sampling. -/
abbrev Observation := Wallet.View s.A s.W (Fin 6 → Nat) s.Sig s.N s.P

/-- App. C.B–C, one enrolled vector and fresh nonce law. -/
def run (m : Fin 6 → Nat) (nonce : Law s.N) :=
  Wallet.one s.start m s.sign nonce s.wallet s.verify

/-- App. C.B–C, exact forbidden-scalar tests on one common tape. Additional
    independent masks and replies may be drawn by the continuation.
    Borrowing a successful transcript in place of a failed run is excluded. -/
def guards {F : Type} {n : Nat} (m : Fin 6 → Nat) (nonce : Law s.N)
    (draw : Law F) (bad : Fin n → F) (play : (Fin n → F) → Law s.Observation) : Prop :=
  sameLaw (independent n (X := fun _ => F) (fun _ => draw) >>= play) (s.run m nonce) ∧
  ∀ tape z, possible (play tape) z →
    (Wallet.success m s.valid z ↔ ∀ i, tape i ≠ bad i)

/-- App. C.B–C, two forbidden exponents, uniform commitment and response
    guards, possible preparation stops and one wide challenge. The proof
    must justify each charge on the actual unfiltered service program. -/
def bbsGuards (m : Fin 6 → Nat) (nonce : Law s.N) (pm : Bool)
    {T : Type} (audit : Law T) (out : T → s.Observation)
    (bad : Fin (16 + 3*pm.toNat) → T → Prop) (wide : T → Prop) : Prop :=
  sameLaw (out <$> audit) (s.run m nonce) ∧
  (∀ z, possible audit z → ¬ Wallet.success m s.valid (out z) →
    wide z ∨ ∃ i, bad i z) ∧
  (∀ i, probability audit (bad i) ≤ (scalarOrder : Cost)⁻¹) ∧
  probability audit wide ≤ 2 / scalarOrder

end Showing
end
end CredProofs.Schemes
