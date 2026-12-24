import CredProofs.Security.Concrete.CacheVisits

/-! §VII.C. Direct and delayed signing cannot alter the cache. An atomic release, a refusal and a funded verifier rejection preserve finite charged snapshots. -/
namespace CredProofs.Security.Concrete.CacheRoster
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster Concrete.CacheVisits
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool)

theorem fill (j : s.Journal) (xs : Bundle s.slots (s.Request × Option s.Credential))
    (ok : valid s j) (y) (hy : possible (Multiple.fill s live j xs) y) : valid s y.2 := by
  induction xs generalizing j y with
  | nil => rw [eq_of_mem_support_pure _ hy]; exact ok
  | cons u xs ih =>
    rcases u with ⟨i,q,a⟩
    rw [Multiple.fill.eq_def s live j ((i,q,a)::xs)] at hy
    cases a with
    | some v =>
      simp only [possible,pure_bind,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at hy
      obtain ⟨r,z,hz,rfl⟩ := hy
      exact ih j ok (r,z) hz
    | none =>
      simp only [possible,call,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨_|w,_,hy⟩ := hy
      · rw [eq_of_mem_support_pure _ hy]; exact ok
      · erw [mem_support_bind_iff] at hy
        obtain ⟨r,hr,hy⟩ := hy
        rw [eq_of_mem_support_pure _ hy]
        refine ih _ ?_ r hr
        exact ok

variable (z : State s p) (ok : valid s z.journal)
include ok

theorem release (u : Fin p.holders) (y) (hy : possible (Multiple.release s p live b z u) y) :
    valid s y.2.journal := by
  simp only [possible,Multiple.release] at hy
  split at hy
  · erw [mem_support_bind_iff] at hy
    obtain ⟨⟨t,j⟩,hj,hy⟩ := hy
    have vj : valid s j := fill s live _ _ ok _ hj
    cases t with
    | none => rw [eq_of_mem_support_pure _ hy]; exact vj
    | some ys =>
      dsimp only at hy
      split at hy
      · rw [eq_of_mem_support_pure _ hy]; exact ok
      · rw [eq_of_mem_support_pure _ hy]; exact vj
  · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem verify (q : Q) (y : Answer s p × State s p)
    (hy : possible (step s p live b judge none z (.verify q)) y) : valid s y.2.journal := by
  by_cases zero : b.verify-z.checks = 0
  · simp [possible,step,Roster.verify,zero] at hy
    subst y; exact ok
  simp only [possible,step,Roster.verify,zero,↓reduceIte,bind_assoc,pure_bind,
    mem_support_bind_iff,mem_support_pure_iff] at hy
  obtain ⟨⟨a,t₁⟩,ha,⟨u,t₂⟩,hu,⟨v,t₃⟩,hv,⟨w,t₄⟩,hw,rfl⟩ := hy
  have h₁ := Footprint.entry _ ok.1 _ _ ha
  have h₂ := Footprint.entry _ h₁ _ _ hu
  have h₃ := Footprint.entry _ h₂ _ _ hv
  exact ⟨Footprint.entry _ h₃ _ _ hw,ok.2⟩

theorem showing (good : preserves s live.display) (u : Fin p.holders) (i : Fin s.slots)
    (n : s.Nonce) (y : Answer s p × State s p)
    (hy : possible (step s p live b judge none z (.display u i n)) y) :
    valid s y.2.journal := by
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ok
  split at hy
  · rename_i h opened
    split at hy
    · rename_i q a seen
      cases a with
      | none => rw [eq_of_mem_support_pure _ hy]; exact ok
      | some sig =>
        erw [mem_support_bind_iff] at hy
        obtain ⟨out,hv,hy⟩ := hy
        rw [eq_of_mem_support_pure _ hy]
        refine ⟨good q h sig n _ ok.1 out hv,?_⟩
        intro r hr
        rcases List.mem_append.mp hr with prior|now
        · exact ok.2 _ prior
        · rw [List.mem_singleton.mp now]; exact ok.1
    · rw [eq_of_mem_support_pure _ hy]; exact ok
  · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem every (good : preserves s live.display) (m : Move s p) (y)
    (hy : possible (step s p live b judge none z m) y) : valid s y.2.journal := by
  cases m with
  | verify q => exact verify s p live b judge z ok q y hy
  | corrupt u => exact release s p live b z ok u y hy
  | display u i n => exact showing s p live b judge z ok good u i n y hy
  | read a =>
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    erw [mem_support_bind_iff] at hy
    obtain ⟨⟨w,t⟩,seen,result⟩ := hy
    rw [eq_of_mem_support_pure _ result]
    exact ⟨Footprint.entry _ ok.1 _ _ seen,ok.2⟩
  | direct q =>
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    simp only [call,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨sig,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]; exact ok
  | register u =>
    cases key : (z.accounts u).key with
    | some h =>
      simp [possible,step,key] at hy
      subst y; exact ok
    | none =>
      simp only [possible,step,key,Roster.register,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨a,ha,hy⟩ := hy
      rw [eq_of_mem_support_pure _ hy]; exact ok
  | enroll u i m =>
    simp only [possible,step] at hy
    split at hy
    · split at hy
      · rw [eq_of_mem_support_pure _ hy]; exact ok
      split at hy
      · rw [eq_of_mem_support_pure _ hy]; exact ok
      simp only [call,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨sig,_,hy⟩ := hy
      split at hy <;> rw [eq_of_mem_support_pure _ hy] <;> exact ok
    · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem finite (good : preserves s live.display) (d : Nat) (f : Program s p X d) (y)
    (hy : possible (execute s p live b judge none d z f) y) :
    valid s y.2.journal := by
  induction d generalizing z y with
  | zero =>
    erw [execute,possible,support_map] at hy
    obtain ⟨_,_,rfl⟩ := hy
    exact ok
  | succ d ih =>
    rw [execute,possible,mem_support_bind_iff] at hy
    obtain ⟨_|⟨a,next⟩,_,hy⟩ := hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    erw [mem_support_bind_iff] at hy
    obtain ⟨⟨v,j⟩,hv,hy⟩ := hy
    have hj : valid s j.journal := every s p live b judge z ok good a _ hv
    dsimp only at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact hj
    · exact ih j hj (next v) _ hy

end CredProofs.Security.Concrete.CacheRoster
