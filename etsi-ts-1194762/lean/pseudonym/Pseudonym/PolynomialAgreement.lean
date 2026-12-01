-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.Protocol
import Pseudonym.PolynomialThreshold
import Pseudonym.UnlinkabilityDDH

/-!
# Agreement of the polynomial pseudonym models

The socket's group output and the DDH real experiment use the same coefficient
order and evaluation as the post-discrete-log observation model. The scalar log
in this correspondence is taken relative to the nonidentity scope point `OP`.
-/

namespace Pseudonym

open Matrix Polynomial

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- The socket's scalar formula evaluates the seed polynomial. -/
theorem polynomialValue_eq_eval (z : F) (m : Fin k → F) :
    polynomialValue z m = (seedPolynomial m).eval z := by
  simpa [polynomialValue, polynomialObservationMatrix, Matrix.mulVec, dotProduct, mul_comm]
    using polynomial_observations_apply (fun _ : Fin 1 => z) m 0

/-- The socket's group output scales the scope point by the polynomial evaluation. -/
theorem Statement.output_eq_eval_smul (s : Statement F G k) (m : Fin k → F) :
    s.output m = (seedPolynomial m).eval s.z • s.op := by
  rw [Statement.output, polynomialValue_eq_eval]

/-- At a nonidentity scope point, the unique scalar giving the prescribed group output
is the model's post-discrete-log observation. -/
theorem Statement.normalized_output_log_iff (s : Statement F G k) (hop : s.op ≠ 0)
    (m : Fin k → F) (value : F) :
    value • s.op = s.output m ↔ value = (seedPolynomial m).eval s.z := by
  rw [s.output_eq_eval_smul]
  exact (smul_left_injective F hop).eq_iff

/-- For an admitted witness, a normalized discrete log of the public nym is the evaluation
of the polynomial whose coefficients are the seed scalars in its openings. -/
theorem normalized_nym_log_iff (pg : Socket.PedGens G) (s : Statement F G k) (w : Openings F k)
    (hw : ValidWitness pg s w) (value : F) :
    value • s.op = s.nym ↔ value = (seedPolynomial (fun i => (w i).1)).eval s.z := by
  have hn : (∑ i, (w i).1 • s.bases i) = s.nym := congrArg Prod.snd hw.2.2
  rw [← hn, weighted_sum_eq_polynomial]
  exact s.normalized_output_log_iff hw.1.2.2.1 _ value

open UnlinkabilityDDH in
/-- The DDH experiment's split seed uses the same constant term and ascending coefficient
order as the socket and post-discrete-log models. -/
theorem ddh_seedValue_eq_eval (seed : UnlinkabilityDDH.Polynomial.Seed F k) (z : F) :
    UnlinkabilityDDH.Polynomial.seedValue seed z =
      (seedPolynomial (fun i : Fin (k + 1) =>
        ((Fin.cons (α := fun _ => Nonzero F) seed.1 seed.2 i) : F))).eval z := by
  rw [← polynomialValue_eq_eval]
  exact UnlinkabilityDDH.Polynomial.seedValue_eq_sum seed z

open UnlinkabilityDDH in
/-- The output of the real DDH view scales its scope point by the same polynomial
evaluation used by the socket and the post-discrete-log observation model. -/
theorem ddh_realView_pseudonym_eq_eval_smul {Scope : Type*} (g : G)
    (seed : UnlinkabilityDDH.Polynomial.Seed F k) (evaluation : Scope → F)
    (bases : Scope → Nonzero F) (scope : Scope) :
    let view := UnlinkabilityDDH.Polynomial.realView g seed evaluation bases
    view.pseudonym scope =
      (seedPolynomial (fun i : Fin (k + 1) =>
        ((Fin.cons (α := fun _ => Nonzero F) seed.1 seed.2 i) : F))).eval
        (view.table.evaluation scope) • view.table.base scope := by
  simpa only [ddh_seedValue_eq_eval] using
    UnlinkabilityDDH.Polynomial.realView_pseudonym_eq g seed evaluation bases scope

end Pseudonym
