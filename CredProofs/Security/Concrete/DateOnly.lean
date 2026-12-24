import CredProofs.Security.Concrete.ReplayKit

/-! App. D.C. DATE receives only the opening of the first committed coordinate. Conflict and the native alternative both produce a checked nonzero relation. -/
namespace CredProofs.Security.Concrete.DateOnly
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.Wiring
open Model Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
variable (s : Setup G)
abbrev Transcript (G : Type) := Date.Transcript Fr G 15
abbrev Output := (Nat × Fr) ⊕ Pair

def ask (f : Header K N D G) (p : Transcript G) : DateKey K N D G :=
  Date.payload f.context f.digest f.nonce 0 40176 (f.commitments 0) s.g s.h p

def valid (f : Header K N D G) (p : Transcript G) (w : Word) : Prop :=
  Date.accepts 0 40176 (f.commitments 0) s.g decode w p

def read (p q : Transcript G) : Output := Date.read 0 40176 p q

theorem qualified (f j : Header K N D G) (p q : Transcript G) (u v : Word)
    (first : ask s f p = ask s j q) (left : valid s f p u) (right : valid s j q v)
    (diff : Readers.compatible (decode (F:=Fr)) u v) :
    Date.explains s.g s.h (f.commitments 0) 0 40176 (read p q) := by
  have ea := congrArg (fun z : DateKey K N D G => z.2.2.2.2.2) first
  change (f.commitments 0,Date.first s.g s.h p) = (j.commitments 0,Date.first s.g s.h q) at ea
  obtain ⟨eq,h⟩ := Prod.mk.inj ea
  exact Predicates.Digits.read _ _ _ _ _ _ _
    ⟨left.1,by rw [eq]; exact right.1,h,by rw [left.2,right.2]; exact diff⟩

def same (a : Pair) (r : Output) : Prop :=
  ∃ v, r = .inl (v,a.2) ∧ v ≤ 40176 ∧ (v : Fr) = a.1

def relation (a : Pair) (r : Output) : Prop :=
  ∃ e, Date.compareOpening a r = some e ∧ e ≠ 0 ∧ point s e = 0

theorem join (a : Pair) (r : Output) (d : G) (op : point s a = d)
    (ok : Date.explains s.g s.h d 0 40176 r) : same a r ∨ relation s a r := by
  rcases r with ⟨v,u⟩|⟨x,y⟩
  · by_cases eq : a = ((v : Fr),u)
    · subst a
      exact .inl ⟨v,rfl,ok.2.1,rfl⟩
    refine .inr ⟨a - ((v : Fr),u),by simp [Date.compareOpening,eq],sub_ne_zero.mpr eq,?_⟩
    change a.1 • s.g + a.2 • s.h = d at op
    change (a.1 - (v : Fr)) • s.g + (a.2-u) • s.h = 0
    rw [sub_smul,sub_smul,sub_add_sub_comm,op,ok.2.2,sub_self]
  · exact .inr ⟨(x,y),rfl,fun h => ok.1 (congrArg Prod.fst h),ok.2⟩
end

end CredProofs.Security.Concrete.DateOnly
