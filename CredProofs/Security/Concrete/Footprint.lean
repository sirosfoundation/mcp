import CredProofs.Security.Concrete.Writes
import CredProofs.Security.Credential.Collection

/-! §VII. All attempts grow the table only at paid addresses. The three-read refusal retains these writes. -/
namespace CredProofs.Security.Concrete.Footprint
open OracleComp ENNReal Schemes Primitives

open Credential.Collection
variable {A W : Type} (o : Oracle A W) {t u : Table A W}

def adds (t u : Table A W) (n : Nat) : Prop :=
  Oracle.extendsTable t u ∧ ∃ xs : List A, xs.length ≤ n ∧
    ∀ i, t i = none → (u i).isSome → i ∈ xs

theorem empty (t : Table A W) (n : Nat) (finite : Oracle.consistent t) :
    adds t t n := by
  refine ⟨⟨finite,fun _ _ => id⟩,[],Nat.zero_le _,?_⟩
  intro i eq h
  simp [eq] at h

theorem unaffected (i a : A) (w : W) (h : possible (o.step t a) (w,u))
    (different : i ≠ a) : u i = t i := by
  cases eq : t a with
  | none =>
    rw [Writes.fresh o t _ eq,possible,mem_support_bind_iff] at h
    obtain ⟨v,_,h⟩ := h
    cases eq_of_mem_support_pure _ h
    exact Writes.other _ _ _ _ _ different
  | some v =>
    simp [possible,Oracle.step,Oracle.lookup,eq] at h
    exact congrFun h.2 i

theorem entry (ht : Oracle.consistent t) (a : A) (w : W)
    (h : possible (o.step t a) (w,u)) : Oracle.consistent u :=
  (one o ht a _ _ h).1.1

theorem final {a : Fin 4 → A}
    (keep : Four.keeps t u) (last : Oracle.consistent u)
    (unchanged : ∀ i, (∀ j, i ≠ a j) → u i = t i) : adds t u 4 := by
  refine ⟨⟨last,keep⟩,List.ofFn a,by simp,?_⟩
  intro i old fresh
  rw [List.mem_ofFn]
  by_contra miss
  rw [unchanged i (fun j eq => miss ⟨j,eq.symm⟩),old] at fresh
  contradiction

theorem three (a : Fin 4 → A) (ht : Oracle.consistent t)
    (h : possible (SharpDisplay.three o a t) u) : adds t u 4 := by
  simp only [possible,SharpDisplay.three,mem_support_bind_iff,Prod.exists,
    mem_support_pure_iff] at h
  obtain ⟨w,r,h₀,x,s,h₁,y,z,h₂,rfl⟩ := h
  have hr := entry o ht _ _ h₀
  have hs := entry o hr _ _ h₁
  refine final (a:=a) ?_ (entry o hs _ _ h₂) ?_
  · intro i q old
    exact (Four.step _ h₂).1 i q ((Four.step _ h₁).1 i q ((Four.step _ h₀).1 i q old))
  · intro i ne
    rw [unaffected o _ _ _ h₂ (ne 2),unaffected o _ _ _ h₁ (ne 1),
      unaffected o _ _ _ h₀ (ne 0)]

theorem four (a : Fin 4 → A) (ht : Oracle.consistent t) {w : Fin 4 → W}
    (h : possible (Four.read o a t) (w,u)) : adds t u 4 := by
  have keep := (Four.support_read _ h).1
  simp only [possible,Four.read,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at h
  obtain ⟨_,r,h₀,_,s,h₁,_,v,h₂,_,z,h₃,e⟩ := h
  cases e
  have hr := entry o ht _ _ h₀
  have hs := entry o hr _ _ h₁
  have hv := entry o hs _ _ h₂
  refine final (a:=a) keep (entry o hv _ _ h₃) ?_
  intro i ne
  rw [unaffected o _ _ _ h₃ (ne 3),unaffected o _ _ _ h₂ (ne 2),
    unaffected o _ _ _ h₁ (ne 1),unaffected o _ _ _ h₀ (ne 0)]

end CredProofs.Security.Concrete.Footprint
