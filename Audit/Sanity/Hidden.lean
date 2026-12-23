import Audit.Sanity.Private
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation
theorem distinct : distance (s.real x w) (s.simulated (sim true) x) = 1 := by
  apply apart
  intro eq
  have contra : (some false : Option Bool) = some true := congrArg (fun r : s.View => r.2.2.1) eq
  contradiction
theorem inaccurate : ¬s.Accurate (sim true) 0 := by
  intro hyp
  have bound := hyp () x w ok
  rw [distinct] at bound
  simp at bound
theorem wrong : ¬s.corePrivate (hs true) 0 := by
  intro hyp
  have bound := hyp () () (coreInput x msg) cv (by simp [possible,c]; rfl) trivial
    ⟨trivial,by simp [coreInput,x,req],fun _ => rfl⟩
  have eq : distance (s.core.real () (coreInput x msg) cv)
      (s.core.simulated (hs true) () (coreInput x msg)) = 1 := by
    apply apart; intro contra
    exact (show (some false : Option Bool) ≠ some true by decide) (congrArg Prod.snd contra)
  rw [eq] at bound
  simp at bound

-- NEG Th.directPrivacy
example : drop% 3 (fun h : Th.directPrivacy => h s () (hs true) (fs false)
    (fun b => b = sim true) 0 0) := by
  rw [zero_add]
  exact ⟨visible,hid,wrong,familyPrivate,rfl,fun ⟨_,eq,_,ha⟩ => inaccurate (eq ▸ ha)⟩

-- NEG Lem.sandwich
example : drop% 1 (fun h : Lem.sandwich => (h s () x w ok (sim true)).2 (hs true) 0) := by
  refine ⟨wrong,law _,?_⟩
  have eq : distance (s.retain <$> s.real x w) (s.retain <$> s.simulated (sim true) x) = 0 := dd _
  rw [eq,distinct]
  simp

-- NEG Th.reuse
example : drop% 3 (fun h : Th.reuse =>
    h.2 good good (sim false) (sim true) (hs true) 0 0 0 0) := by
  simp only [zero_add]
  exact ⟨calibrated,fun _ y a => ⟨y,a,le_of_eq (dd _),le_of_eq (dd _)⟩,wrong,
    fun _ _ _ => law _,inaccurate⟩

def dead : F.Members := fun _ =>
  ⟨Unit, Bool, pure (), fun _ _ _ _ => pure (some false), fun _ _ _ _ _ => False⟩
def withDead (ok : Prop) : Side F dead :=
  ⟨Unit,auth ok,fun _ _ => True,(side ok).core⟩
-- NEG Cor.fail
example : drop% 3 (fun h : Cor.fail => h (withDead False) (withDead True) 0 0 0) := by
  simp only [mul_zero,add_zero,min_eq_right zero_le_one]
  refine ⟨zero_le_one,fun _ _ _ el => False.elim el.2.1,?_,
    fun _ _ _ _ _ _ _ => le_of_eq (coreOk _ _ _ _),?_⟩
  · intro cov
    obtain ⟨_,a,_⟩ := cov req ⟨(),(),w⟩ ok
    exact a.2.1
  · intro hyp
    have no := hyp () x w ok
    have eq : (withDead True).installation.failure () x w = 1 := by
      apply always
      intro z yes
      obtain ⟨_,_,abs⟩ := yes.2.2 (0 : Fin 2)
      exact abs
    rw [eq] at no
    simp at no
end Sanity
