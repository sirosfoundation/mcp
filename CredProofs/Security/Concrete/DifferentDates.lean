import CredProofs.Security.Concrete.PsOne

/-! App. E.B. An actual pair of in-range nonzero dates with the same disclosure and valid polynomial at the registered scope. -/
namespace CredProofs.Security.Concrete.DifferentDates
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.Records
noncomputable section
variable {G : Type} [AddCommGroup G] [Module Fr G]

theorem adjust (z c : Fr) (hc : c ≠ 0) :
    ∃ t b : Fr, t ≠ 1 ∧ t ≠ 0 ∧ t.val ≤ 40176 ∧ b ≠ 0 ∧ b + z * t = c + z := by
  by_cases h : c - z = 0
  · refine ⟨3,c-2*z,by decide,by decide,by decide,?_,by ring⟩
    rw [← sub_eq_zero.mp h,two_mul,sub_add_cancel_left]
    exact neg_ne_zero.mpr hc
  · exact ⟨2,c-z,by decide,by decide,by decide,h,by ring⟩

theorem distinct (s : NativePair.Setup G) (ns : s.scope ≠ 0) (nb : s.base ≠ 0) :
    ∃ m u : Vector6, m 0 = u 0 ∧ m 1 ≠ u 1 ∧
      Pseudonym.nym s.z s.scope m = Pseudonym.nym s.z s.scope u ∧
      Owners.usable s.scope s.base s.z m ∧ Owners.usable s.scope s.base s.z u := by
  obtain ⟨c,ok⟩ := records s.z s.scope s.base ns nb
  let m := record c 0
  have good : Owners.usable s.scope s.base s.z m :=
    ⟨(ok 0).1,(ok 0).2.2.2⟩
  have hc : c ≠ 0 := ((admission _).mp good.1).2
  obtain ⟨t,b,ne,nt,ht,hn,eq⟩ := adjust s.z c hc
  let u : Vector6 := ![0,t,b,0,0,0]
  have same : Pseudonym.nym s.z s.scope m = Pseudonym.nym s.z s.scope u := by
    change (c+s.z*1) • s.scope = (b+s.z*t) • s.scope
    rw [mul_one,eq]
  refine ⟨m,u,rfl,ne.symm,same,good,(admission _).mpr ⟨nt,hn⟩,ht,?_⟩
  rw [← same]
  exact good.2.2
end

end CredProofs.Security.Concrete.DifferentDates
