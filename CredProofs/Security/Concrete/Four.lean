import CredProofs.Schemes.Common
import CredProofs.Primitives.Oracle

/-! App. D.E. Four funded reads on one persistent table, including repeated addresses and arbitrary prior entries. -/
namespace CredProofs.Security.Concrete.Four
open OracleComp ENNReal Schemes Primitives

variable {A W : Type} (o : Oracle A W)

def read (addr : Fin 4 → A) (t : Table A W) : Law ((Fin 4 → W) × Table A W) := do
  let (a,t₁) ← o.step t (addr 0)
  let (b,t₂) ← o.step t₁ (addr 1)
  let (c,t₃) ← o.step t₂ (addr 2)
  let (d,t₄) ← o.step t₃ (addr 3)
  return (![a,b,c,d],t₄)

def keeps (t u : Table A W) := ∀ a w, t a = some w → u a = some w

theorem step {t u : Table A W} {a : A} {w : W}
    (h : possible (o.step t a) (w,u)) : keeps t u ∧ u a = some w := by
  let := o.equal
  simp only [possible,Oracle.step,Oracle.lookup] at h
  cases eq : t a with
  | none =>
    rw [eq] at h
    erw [mem_support_bind_iff] at h
    obtain ⟨r,_,h⟩ := h
    cases eq_of_mem_support_pure _ h
    refine ⟨?_,Function.update_self ..⟩
    intro i word hi
    have ne : i ≠ a := by rintro rfl; rw [hi] at eq; contradiction
    exact (Function.update_of_ne ne _ _).trans hi
  | some r =>
    rw [eq] at h
    cases eq_of_mem_support_pure _ h
    exact ⟨fun _ _ => id,eq⟩

theorem support_read {t u : Table A W} {addr : Fin 4 → A} {w : Fin 4 → W}
    (h : possible (read o addr t) (w,u)) :
    keeps t u ∧ ∀ i, u (addr i) = some (w i) := by
  simp only [possible,read,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at h
  obtain ⟨a,y,ha,b,z,hb,c,v,hc,d,p,hd,h⟩ := h
  cases h
  obtain ⟨l,a'⟩ := step o ha
  obtain ⟨m,b'⟩ := step o hb
  obtain ⟨n,c'⟩ := step o hc
  obtain ⟨r,d'⟩ := step o hd
  refine ⟨fun i x q => r i x (n i x (m i x (l i x q))),?_⟩
  intro i
  fin_cases i
  · exact r _ _ (n _ _ (m _ _ a'))
  · exact r _ _ (n _ _ b')
  · exact r _ _ c'
  · exact d'

theorem cached {addr : Fin 4 → A} {t : Table A W} {w : Fin 4 → W}
    (hit : ∀ i, t (addr i) = some (w i)) :
    read o addr t = pure (w,t) := by
  have vec : ![w 0,w 1,w 2,w 3] = w := by funext i; fin_cases i <;> rfl
  simp only [read,Oracle.step,Oracle.lookup,hit,pure_bind,vec]

end CredProofs.Security.Concrete.Four
