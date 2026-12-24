import CredProofs.Security.Concrete.DisjointFamily
import CredProofs.Security.Concrete.Wiring

/-! §VII.A. One comparison list for all three openings. The DATE reader can also return its tested relation. -/
namespace CredProofs.Security.Concrete.DisjointJoin
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
variable (s : Setup G)

open Concrete.DisjointFamily Concrete.Wiring
def ordered (m : Vector6) (ρ : Opens) : Pseudonym.Open Fr :=
  fun i => (m (disjoint.positions (disjoint.coefficients i)),ρ (disjoint.coefficients i))

abbrev Wired (G : Type) := List (Fin 3 × Pair × List G)

def openAt (m : Vector6) (ρ : Opens) (i : Fin 3) : Pair :=
  (m (disjoint.positions i),ρ i)

def entries (C : Fin 3 → G) (r : Part) : Wired G :=
  let coeff := fun i => (disjoint.coefficients i,r.coefficients i,[C (disjoint.coefficients i)])
  match r.range with
  | .inl (v,u) => (disjoint.date,((v : Fr),u),[C disjoint.date]) :: List.ofFn coeff
  | .inr _ => List.ofFn coeff

def clash (C : Fin 3 → G) (r : Part) (op : Fin 3 → Pair) : Prop :=
  ∃ i a cs d, (i,a,cs) ∈ entries C r ∧ d ∈ cs ∧
    a ≠ op i ∧ point s a = d ∧ point s (op i) = d ∧ point s (a - op i) = 0

def agrees (nym : G) (m : Vector6) (ρ : Opens) (r : Part) : Prop :=
  (∃ v, r.range = .inl (v,ρ disjoint.date) ∧ v ≤ 40176 ∧ (v : Fr) = m 1) ∧
  r.coefficients = ordered m ρ ∧ polynomial s m = nym

theorem equal (C : Fin 3 → G) (r : Part) (op : Fin 3 → Pair)
    (opens : ∀ i, point s (op i) = C i)
    (ok : ¬clash s C r op) (i : Fin 3) (a : Pair)
    (listed : (i,a,[C i]) ∈ entries C r) (ha : point s a = C i) :
    a = op i := by
  by_contra diff
  refine ok ⟨i,a,[C i],C i,listed,by simp,diff,ha,opens i,?_⟩
  have eq := ha.trans (opens i).symm
  unfold point at *
  simp only [Prod.fst_sub,Prod.snd_sub,sub_smul,sub_add_sub_comm,eq,sub_self]

theorem check (C : Fin 3 → G) (nym : G) (m : Vector6) (ρ : Opens) (r : Part)
    (valid : goodAt s C nym r) (opens : commitsAt s m ρ = C) :
    agrees s nym m ρ r ∨ clash s C r (openAt m ρ) ∨ exceptional s r := by
  rcases valid with ⟨date,pm⟩
  by_cases bad : clash s C r (openAt m ρ)
  · exact .inr (.inl bad)
  have link := equal s C r (openAt m ρ) (fun i => congrFun opens i) bad
  cases hd : r.range with
  | inl a =>
    rcases a with ⟨v,u⟩
    rw [hd] at date
    simp only [Date.explains] at date
    have d := link disjoint.date ((v:Fr),u) (by simp [entries,hd]) date.2.2
    have e : r.coefficients = ordered m ρ := by
      funext i
      refine link (disjoint.coefficients i) (r.coefficients i) ?_ (congrFun (congrArg Prod.fst pm) i)
      simp only [entries,hd,List.mem_cons,List.mem_ofFn]
      exact .inr ⟨i,rfl⟩
    have ny := congrArg Prod.snd pm
    rw [e] at ny
    refine .inl ⟨⟨v,?_,date.2.1,congrArg Prod.fst d⟩,e,ny⟩
    rw [hd,show u = ρ disjoint.date from congrArg Prod.snd d]
  | inr a =>
    rw [hd] at date
    exact .inr (.inr ⟨a,by simp [extra,hd],date⟩)

def resolved (C : Fin 3 → G) (nym : G) (m : Vector6) (ρ : Opens) (r : Part) :=
  agrees s nym m ρ r ∨ clash s C r (openAt m ρ) ∨ exceptional s r

theorem attach (f : Frame K N D G) (p : Proof G) (h : Pairs s f p)
    (m : Vector6) (ρ : Opens) (opens : commitsAt s m ρ = f.commitments) :
    resolved s f.commitments p.nym m ρ (read p h.a h.b) :=
  check s _ _ _ _ _ (DisjointFamily.qualified s f p h) opens

end

end CredProofs.Security.Concrete.DisjointJoin
