import CredProofs.Security.Issuer.Ledger
import CredProofs.Theory.Oracle.Visits

/-! §VII.D. Replace the displays on the eager path using the history charge of §V.D. -/
namespace CredProofs.Results.ServiceVisits
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Theory.Oracle Security Security.Issuer
open Security.Holders Holders.Batch Schemes.Multiple Schemes.Roster
open Issuer.Multiple Issuer.Roster Issuer.Ledger
variable (a : x.Aux)
variable (pol : x.policy .multiple b) (hk : possible x.keys k) (showing : x.shows .multiple b r)
    (old : Option game.Row) (ha : possible (x.registration.auxiliary k) (some (old,a)))

include hk showing ha

theorem each {z : StateFor x} (ok : real x b r k z) (m : Move x.base x.port) :
    Ledger.compatible x b r k a z m := by
  cases m with
  | corrupt u => exact Ledger.released x b r k a ok u
  | display u i n => exact Ledger.visit x b r k a ok showing hk old ha u i n
  | direct q =>
    apply free x b r k a _ rfl
    intro y hy
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]
    simp only [call,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨_,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]
  | register u =>
    apply free x b r k a _ rfl
    intro y hy
    cases key : (z.accounts u).key with
    | some h => simp [possible,step,key] at hy; subst y; rfl
    | none =>
      simp only [possible,step,key,Schemes.Roster.register,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨_,_,hy⟩ := hy
      rw [eq_of_mem_support_pure _ hy]
  | enroll u i q =>
    apply free x b r k a _ rfl
    intro y hy
    simp only [possible,step] at hy
    split at hy
    · split at hy
      · rw [eq_of_mem_support_pure _ hy]
      split at hy
      · rw [eq_of_mem_support_pure _ hy]
      simp only [call,bind_assoc,pure_bind] at hy
      erw [mem_support_bind_iff] at hy
      obtain ⟨_|_,_,hy⟩ := hy <;> rw [eq_of_mem_support_pure _ hy]
    · rw [eq_of_mem_support_pure _ hy]
  | verify q =>
    apply free x b r k a _ rfl
    intro y hy
    by_cases zero : b.verify-z.checks = 0
    · simp [possible,step,Schemes.Roster.verify,zero] at hy; subst y; rfl
    simp only [possible,step,Schemes.Roster.verify,zero,↓reduceIte,bind_assoc,pure_bind,
      mem_support_bind_iff,mem_support_pure_iff] at hy
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hy
    rfl
  | read q =>
    apply free x b r k a _ rfl
    intro y hy
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]
    erw [mem_support_bind_iff] at hy
    obtain ⟨⟨_,_⟩,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]

include pol

def pay (v : ProgramResult x.base x.port game.State) := due x b r k v.2

theorem visits (n : Nat) (program : Program x.base x.port game.State n)
    (z : StateFor x) (ok : real x b r k z) :
    distance (execute x.base x.port (access x k) b (x.judge k) none n z program)
      (execute x.base x.port (hybrid x k a) b (x.judge k) none n z program) +
      due x b r k z ≤
        mean (execute x.base x.port (access x k) b (x.judge k) none n z program) (pay x b r k) := by
  induction n generalizing z with
  | zero =>
    rw [execute,execute,distance_self,zero_add]
    erw [under_map]
    exact (constant (show Law game.State from program) (due x b r k z)).symm.le
  | succ n ih =>
    rw [execute,execute]
    refine Visits.carry _ _ _ _ _ _ 0 (distance_self _).le ?_
    intro v _
    rw [add_zero]
    rcases v with v|⟨m,cont⟩
    · simp [distance_self,on_pure,pay]
    · obtain ⟨amount,le,book⟩ := each x b r k a hk showing old ha ok m
      refine Visits.carry (step x.base x.port (access x k) b (x.judge k) none z m)
        (step x.base x.port (hybrid x k a) b (x.judge k) none z m) _ _ _ _ amount le ?_
      rintro ⟨w,t⟩ ht
      have inv : real x b r k t := Active.every x b r k ok pol hk showing m (w,t) ht
      rw [← book (w,t) ht]
      simp only [inv.2.1,Bool.false_eq_true,↓reduceIte]
      exact ih (cont w) t inv

def intermediate :=
  execute x.base x.port (hybrid x k a) b (x.judge k) none x.depth
    (start x.base x.port) (x.controller (x.publish k))

theorem total : distance (joint x b k none) (intermediate x b k a) ≤
    Stage.weight x .multiple b r k := by
  have h := visits x b r k a pol hk showing old ha x.depth (x.controller (x.publish k))
    _ (Active.initial x b r k)
  rw [Stage.weight,Active.eager_law,under_map]
  refine (le_add_right (le_refl _)).trans (h.trans (monotone _ _ _ ?_))
  intro z hz
  classical
  unfold pay due Stage.cost drop
  apply le_of_eq
  congr 1
  apply List.map_congr_left
  intro v hv
  have live : x.live .multiple b k v.1 v.2.1 v.2.2 := by
    refine ⟨drop x z,?_,hv⟩
    rw [Active.eager_law,possible,support_map]
    exact ⟨z,hz,rfl⟩
  simp [Ledger.fee,live]

end

end CredProofs.Results.ServiceVisits
