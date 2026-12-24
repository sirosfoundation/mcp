import CredProofs.Security.Concrete.NativeRead
import CredProofs.Schemes.Residuals

/-! §VII.A,C. Compare each actual predicate opening with the opening of its signed coordinate. Expose a tested difference or a native DATE relation. -/
namespace CredProofs.Security.Concrete.Wiring
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.NativePair
variable (s : Setup G)
open Concrete.NativeRead

abbrev Pair := Fr × Fr
abbrev Wired (G : Type) := List (Fin 2 × Pair × List G)

def openAt (m : Vector6) (ρ : Opening) (i : Fin 2) : Pair :=
  (m (overlap.positions i),ρ i)

def point (x : Pair) : G := x.1 • s.g + x.2 • s.h

def entries (C : Fin 2 → G) (r : Part) : Wired G :=
  let coeff := fun i => (overlap.coefficients i,r.coefficients i,[C (overlap.coefficients i)])
  match r.range with
  | .inl (v,u) => (overlap.date,((v : Fr),u),[C overlap.date]) :: List.ofFn coeff
  | .inr _ => List.ofFn coeff

def extra (r : Part) : Option Pair :=
  match r.range with
  | .inl _ => none
  | .inr e => some e

def clash (C : Fin 2 → G) (r : Part) (op : Fin 2 → Pair) : Prop :=
  ∃ i a cs d, (i,a,cs) ∈ entries C r ∧ d ∈ cs ∧
    a ≠ op i ∧ point s a = d ∧ point s (op i) = d ∧ point s (a - op i) = 0

def exceptional (r : Part) : Prop :=
  ∃ a, extra r = some a ∧ a.1 ≠ 0 ∧ point s a = 0

def agrees (nym : G) (m : Vector6) (ρ : Opening) (r : Part) : Prop :=
  (∃ v, r.range = .inl (v,ρ overlap.date) ∧ v ≤ 40176 ∧ (v : Fr) = m 1) ∧
  r.coefficients = inputs m ρ ∧ Pseudonym.nym s.z s.scope m = nym

theorem equal (C : Fin 2 → G) (r : Part) (op : Fin 2 → Pair)
    (opens : ∀ i, point s (op i) = C i)
    (ok : ¬clash s C r op) (i : Fin 2) (a : Pair)
    (listed : (i,a,[C i]) ∈ entries C r) (ha : point s a = C i) :
    a = op i := by
  by_contra diff
  refine ok ⟨i,a,[C i],C i,listed,by simp,diff,ha,opens i,?_⟩
  have eq := ha.trans (opens i).symm
  unfold point at *
  simp only [Prod.fst_sub,Prod.snd_sub,sub_smul,sub_add_sub_comm,eq,sub_self]

theorem check (C : Fin 2 → G) (nym : G) (m : Vector6) (ρ : Opening) (r : Part)
    (valid : good s C nym r) (opens : commits s m ρ = C) :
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
    have d := link overlap.date ((v:Fr),u) (by simp [entries,hd]) date.2.2
    have e : r.coefficients = inputs m ρ := by
      funext i
      refine link (overlap.coefficients i) (r.coefficients i) ?_ (congrFun (congrArg Prod.fst pm) i)
      simp only [entries,hd,List.mem_cons,List.mem_ofFn]
      exact .inr ⟨i,rfl⟩
    have ny := congrArg Prod.snd pm
    rw [e] at ny
    refine .inl ⟨⟨v,?_,date.2.1,congrArg Prod.fst d⟩,e,ny⟩
    rw [hd,show u = ρ overlap.date from congrArg Prod.snd d]
  | inr a =>
    rw [hd] at date
    exact .inr (.inr ⟨a,by simp [extra,hd],date⟩)

end

end CredProofs.Security.Concrete.Wiring
