import CredProofs.Results.DirectPs

/-! App. E.B. On an empty table the direct public bound has zero cover. Equal public inputs give the same simulator independently of the transfer argument. -/
namespace CredProofs.Results.PsClear
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Schemes.Honest Concrete.Kept Concrete.PsBoard Concrete.PsOne
open Lemmas.Probability.Distance MeasureTheory
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
  (s : PsPort.Config G H T N D) (pm : Bool)
local notation "blank" => (fun _ => none : Board G H T N D)

private theorem at_zero {X : Type} (p q : Law X) (h : distance p q = 0) : p =ᵈ q := by
  let : MeasurableSpace X := ⊤
  intro event
  have one : probability p event ≤ probability q event + distance p q :=
    prEvent_le_prEvent_add_measureETVDist p q event Measurable.of_discrete
  have two : probability q event ≤ probability p event + distance q p :=
    prEvent_le_prEvent_add_measureETVDist q p event Measurable.of_discrete
  rw [h,add_zero] at one
  rw [Lemmas.Probability.Distance.symmetry,h,add_zero] at two
  exact le_antisymm one two

theorem direct (m : Vector6) (p : Law PSKeys) (q : Law N)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    observe s pm blank m p q =ᵈ DirectPs.simulate s pm blank p q m := by
  have cap : limit s pm blank m p q 0 := by
    intro a _
    have empty : PsCharge.prior s pm (disclosed s pm m a) a.2.2 blank = ∅ := by
      unfold PsCharge.prior
      split
      · ext x; simp [PsCharge.chosenSet]
      · rfl
    rw [empty,Finset.card_empty]
  have d0 := DirectPs.averaged s pm blank m p q 0 hh cyc gen ok (by simp [Oracle.consistent]) cap
  simp only [Nat.cast_zero,ENNReal.zero_div,nonpos_iff_eq_zero] at d0
  exact at_zero _ _ d0

theorem equal (m u : Vector6) (p : Law PSKeys) (q : Law N)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m)
    (ok' : Owners.usable s.scope s.base s.z u)
    (d : m 0 = u 0) (same : hide pm (Pseudonym.nym s.z s.scope m) =
      hide pm (Pseudonym.nym s.z s.scope u)) :
    observe s pm blank m p q =ᵈ observe s pm blank u p q := by
  have h := direct s pm m p q hh cyc gen ok
  have z := direct s pm u p q hh cyc gen ok'
  unfold DirectPs.simulate PsBoard.publish at h z
  rw [d,same] at h
  exact h.trans z.symm
end

end CredProofs.Results.PsClear
