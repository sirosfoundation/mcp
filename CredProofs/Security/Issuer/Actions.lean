import CredProofs.Security.Issuer.Roster

/-! §VII.D. Track the real responses to signing, registration, reservation, oracle and verification calls. -/
namespace CredProofs.Security.Issuer.Actions
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Holders Holders.Batch Schemes.Multiple Schemes.Roster
open Issuer.Multiple Issuer.Roster
variable {z : StateFor x} (ok : real x b r k z)
  (pol : x.policy .multiple b) (hk : possible x.keys k) (showing : x.shows .multiple b r)

theorem unlocked (a : Bank x.base) (h : x.base.Secret) (eq : available a = some h) :
    a.key = some h := by
  unfold available at eq
  split at eq <;> simp_all

include ok

include pol hk in
theorem direct (q : x.base.Request) : maintains x b r k z (.direct q) := by
  intro y hy
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ok
  simp only [call,bind_assoc,pure_bind] at hy
  erw [mem_support_bind_iff] at hy
  obtain ⟨_|a,issued,hy⟩ := hy <;> rw [eq_of_mem_support_pure _ hy]
  · exact ⟨ok.1,ok.2⟩
  have good : x.admission (x.publish k) q = true := by
    by_contra ht
    change possible (x.issue k q) (some a) at issued
    rw [pol.2.2.1 k q (Bool.eq_false_iff.mpr ht)] at issued
    cases eq_of_mem_support_pure _ issued
  refine ⟨ok.1,ok.2.1,?_,ok.2.2.2⟩
  intro q' h
  rcases List.mem_append.mp h with old|new
  · exact ok.2.2.1 _ old
  · rw [List.mem_singleton.mp new]
    exact pol.2.2.2.2 k hk q good a issued

theorem register (u : Fin x.port.holders) : maintains x b r k z (.register u) := by
  intro y hy
  cases key : (z.accounts u).key with
  | some h =>
    simp [possible,step,key] at hy
    subst y; exact ok
  | none =>
    simp only [possible,step,key,Schemes.Roster.register,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨a,ha,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]
    refine ⟨put x b r k ok u _ ⟨?_,?_,(ok.1 u).2.2⟩,ok.2⟩
    · intro w hw
      cases Option.some.inj hw; exact ha
    · intro i q v e
      obtain ⟨h,_,eq,_⟩ := (ok.1 u).2.1 i q v e
      rw [key] at eq; contradiction

theorem enroll (u : Fin x.port.holders) (i : Fin x.base.slots) (m : x.base.Input) :
    maintains x b r k z (.enroll u i m) := by
  intro y hy
  simp only [possible,step] at hy
  split at hy
  · rename_i h opened
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact ⟨ok.1,ok.2⟩
    rename_i admitted
    simp only [call,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨_|a,issued,hy⟩ := hy <;> rw [eq_of_mem_support_pure _ hy]
    · exact ⟨ok.1,ok.2⟩
    refine ⟨put x b r k ok u _ ⟨(ok.1 u).1,?_,(ok.1 u).2.2⟩,ok.2⟩
    intro j q v e
    by_cases same : j = i
    · simp only [same,Function.update_self,Option.some.injEq,Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl⟩
      have key := unlocked x _ _ opened
      exact ⟨h,a,key,by simp only [Installation.enrolled,ite_true]; exact ⟨(ok.1 u).1 h key,m,rfl⟩,
        by simpa [access] using admitted,rfl,issued⟩
    exact (ok.1 u).2.1 j q v (by simpa only [Function.update_of_ne same] using e)
  · rw [eq_of_mem_support_pure _ hy]; exact ok

theorem read (a : A) : maintains x b r k z (.read a) := by
  intro y hy
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ok
  rename_i limit
  erw [mem_support_bind_iff] at hy
  obtain ⟨⟨w,t⟩,hv,hy⟩ := hy
  rw [eq_of_mem_support_pure _ hy]
  refine ⟨ok.1,ok.2.1,ok.2.2.1,Nat.lt_of_not_ge limit,ok.2.2.2.2.1,?_⟩
  simpa only [Nat.add_right_comm z.journal.reads 1] using
    History.step x .multiple b r k ok.2.2.2.2.2 a w t hv

theorem verify (q : game.Nonce × game.Packet) : maintains x b r k z (.verify q) := by
  intro y hy
  by_cases zero : b.verify-z.checks = 0
  · simp [possible,step,Schemes.Roster.verify,zero] at hy
    subst y; exact ok
  simp only [possible,step,Schemes.Roster.verify,zero,↓reduceIte,bind_assoc,pure_bind,
    mem_support_bind_iff,mem_support_pure_iff] at hy
  obtain ⟨⟨a,t₁⟩,ha,⟨u,t₂⟩,hu,⟨v,t₃⟩,hv,⟨w,t₄⟩,hw,rfl⟩ := hy
  have h₁ := History.step x .multiple b r k ok.2.2.2.2.2 _ a t₁ ha
  have h₂ := History.step x .multiple b r k h₁ _ u t₂ hu
  have h₃ := History.step x .multiple b r k h₂ _ v t₃ hv
  have h₄ := History.step x .multiple b r k h₃ _ w t₄ hw
  refine ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,by dsimp; omega,?_⟩
  simpa only [Nat.mul_succ,← Nat.add_assoc] using h₄

end

end CredProofs.Security.Issuer.Actions
