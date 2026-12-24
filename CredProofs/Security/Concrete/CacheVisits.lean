import CredProofs.Security.Concrete.Footprint
import CredProofs.Schemes.Installation

/-! §VII. All snapshots taken by the eager service have finite domain. This invariant is independent of its security claim or of eventual acceptance. -/
namespace CredProofs.Security.Concrete.CacheVisits
open OracleComp ENNReal Schemes Primitives

open Model Model.Service
variable {A W : Type} {o : Oracle A W} (s : Service o)

def valid (j : s.Journal) : Prop :=
  Oracle.consistent j.table ∧ ∀ v ∈ j.visits, Oracle.consistent v.2.2

def preserves (f : s.Request → s.Secret → s.Credential → s.Nonce → Table A W →
    Law (s.Notice × Table A W)) : Prop :=
  ∀ q h sig n t, Oracle.consistent t → ∀ x, possible (f q h sig n t) x →
    Oracle.consistent x.2

theorem init : valid s s.start := by
  refine ⟨?_,by simp [start]⟩
  simp [Oracle.consistent,start]

theorem display (b : Limits) (j : s.Journal) (a : Fin s.slots) (n : s.Nonce)
    (ok : valid s j) (good : preserves s s.display) (y : s.Reply × s.Journal)
    (hy : possible (s.step b none j (.display a n)) y) : valid s y.2 := by
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ok
  split at hy
  · rename_i q u sig eq
    cases sig with
    | none => rw [eq_of_mem_support_pure _ hy]; exact ok
    | some sig =>
      erw [mem_support_bind_iff] at hy
      obtain ⟨⟨v,t⟩,seen,result⟩ := hy
      rw [eq_of_mem_support_pure _ result]
      refine ⟨good q u sig n _ ok.1 _ seen,?_⟩
      intro r hr
      rcases List.mem_append.mp hr with prior|now
      · exact ok.2 _ prior
      · rw [List.mem_singleton.mp now]
        exact ok.1
  · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem release (b : Limits) (j : s.Journal) (i : Fin s.slots) (ok : valid s j)
    (y : s.Reply × s.Journal)
    (hy : possible (s.release b j i) y) : valid s y.2 := by
  simp only [possible,Service.release] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ok
  · rename_i q h a eq
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    cases a with
    | some v => simp only [pure_bind] at hy; rw [eq_of_mem_support_pure _ hy]; exact ok
    | none =>
      simp only [sign,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨_|v,hv,result⟩ := hy <;> rw [eq_of_mem_support_pure _ result] <;> exact ok
  · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem actions (b : Limits) (j : s.Journal) (a : s.Action)
    (ok : valid s j) (good : preserves s s.display)
    (y : s.Reply × s.Journal) (hy : possible (s.step b none j a) y) : valid s y.2 := by
  rcases a with q|⟨i,m⟩|⟨i,n⟩|a|u
  · simp only [possible,step,sign,bind_assoc,pure_bind] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    erw [mem_support_bind_iff] at hy
    obtain ⟨_,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]; exact ok
  · simp only [possible,step,reserve] at hy
    split at hy
    · erw [mem_support_bind_iff] at hy
      obtain ⟨⟨q,h⟩,_,hy⟩ := hy
      split at hy
      · rw [eq_of_mem_support_pure _ hy]; exact ok
      simp only [sign,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨_,_,hy⟩ := hy
      rw [eq_of_mem_support_pure _ hy]; exact ok
    · rw [eq_of_mem_support_pure _ hy]; exact ok
  · exact display s b j i n ok good y hy
  · simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    erw [mem_support_bind_iff] at hy
    obtain ⟨⟨w,t⟩,seen,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]
    exact ⟨Footprint.entry _ ok.1 a w seen,ok.2⟩
  · exact release s b j u ok y hy

end CredProofs.Security.Concrete.CacheVisits
