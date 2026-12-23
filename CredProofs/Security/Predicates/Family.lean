import CredProofs.Security.Predicates.Digits
import CredProofs.Security.Predicates.Polynomial
import CredProofs.Schemes.Layouts

/-! §VII.B. The two native returns use the original points, even when both predicates read the same slot. -/
namespace CredProofs.Security.Predicates.Family
open OracleComp ENNReal Schemes Primitives

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n k : Nat}

theorem reconcile [DecidableEq F] (l : Schemes.Layout k 2) (C : Fin k → G)
    (lo hi : Nat) (g h scope : G) (z : F) (nym : G) (a b : Date.Transcript F G n)
    (p q : F × Pseudonym.Open F)
    (date : Date.compatible lo hi (C l.date) g h a b)
    (pm : Pseudonym.first g h scope z (C ∘ l.coefficients) nym p =
      Pseudonym.first g h scope z (C ∘ l.coefficients) nym q)
    (ne : p.1 ≠ q.1) :
    let (D,P) := Pseudonym.project C l.date l.coefficients
    let (d,v) := Pseudonym.both lo hi a b p q
    Date.explains g h D lo hi d ∧ Pseudonym.image g h scope z v = (P,nym) ∧
    ∀ m r, d = .inl (m,r) →
      Pseudonym.shared l.date l.coefficients ((m : F),r) v ∨
      ∃ i, l.coefficients i = l.date ∧
        ∃ e, Date.compareOpening (v i) d = some e ∧ e ≠ 0 ∧ e.1 • g + e.2 • h = 0 := by
  have hd := Digits.read _ _ _ _ _ _ _ date
  have hp := Polynomial.read _ _ _ _ _ _ _ _ pm ne
  dsimp only [Pseudonym.project,Pseudonym.both]
  refine ⟨hd,hp,?_⟩
  intro m r hr
  rw [hr] at hd ⊢
  let v := Pseudonym.recover p q
  by_cases ok : Pseudonym.shared l.date l.coefficients ((m : F),r) v
  · exact .inl ok
  unfold Pseudonym.shared at ok
  push Not at ok
  obtain ⟨i,hi,neq⟩ := ok
  refine .inr ⟨i,hi,v i - ((m : F),r),?_,sub_ne_zero.mpr neq,?_⟩
  · simp [Date.compareOpening,v,show Pseudonym.recover p q i ≠ _ from neq]
  · have eq : (v i).1 • g + (v i).2 • h = C (l.coefficients i) := congrFun (congrArg Prod.fst hp) i
    rw [hi] at eq
    simp only [Date.explains] at hd
    change ((v i).1 - (m : F)) • g + ((v i).2-r) • h = 0
    rw [sub_smul,sub_smul,sub_add_sub_comm,eq,hd.2.2,sub_self]

end CredProofs.Security.Predicates.Family
