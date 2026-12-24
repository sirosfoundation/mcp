import CredProofs.Schemes.Installation
import CredProofs.Security.Issuer.Extra
import CredProofs.Lemmas.Probability.Separated

/-! §VII.B–C. Inserting a successful sample before the other rows. Test coincidence against a fixed earlier output. -/
namespace CredProofs.Security.Issuer.Prepended
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Bind Lemmas.Probability.Expectation Lemmas.Probability.Events
variable {K I R Y S D : Type} (rule : Provider K I R Y S D)
  (p : Profile) (k : K) (r : Nat) (adm : R → Prop)

noncomputable def feeAux (p : Profile) (r : Nat) : Cost :=
  if p = Profile.bbs then 3 / r else 0

def lost (log : List R) (y : Y) (a : Option (Option R × D)) : Prop :=
  ¬ succeeds (fun z => rule.win k (z.1.toList ++ log) y) a

theorem loss (dec : rule.Decomposes) (fit : rule.fits p)
    (sup : p = .bbs → rule.supplied k r adm)
    (log : List R) (out : Y) (win : rule.win k log out) :
    probability (rule.auxiliary k) (lost rule k log out) ≤ feeAux p r := by
  rcases dec p k r adm fit sup with ⟨d,h⟩ | ⟨hp,M,ticket,attempt,hit,law,bad,small,keep⟩
  · rw [h]
    simp [lost,probability,succeeds,win]
  subst p
  rw [law]
  simp only [feeAux,ite_true]
  refine le_trans (prob_bind_le_bad_add ticket attempt (hit out) _ (2/r) ?_) ?_
  · intro m hm good
    refine le_trans (prob_mono _ ?_) (bad m hm)
    rintro (_|⟨row,d⟩) hs fail
    · rfl
    · exact (fail ⟨_,rfl,keep m hm row d hs log out good win⟩).elim
  · have eq : (r : Cost)⁻¹ + 2 / r = 3/r := by simp only [div_eq_mul_inv]; ring
    exact (add_le_add (small out) le_rfl).trans eq.le

end CredProofs.Security.Issuer.Prepended
