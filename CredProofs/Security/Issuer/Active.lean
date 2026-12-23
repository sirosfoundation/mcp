import CredProofs.Security.Issuer.Actions

/-! §VII.C. Support of the complete eager holder program, with all four verifier reads on either decision. -/
namespace CredProofs.Security.Issuer.Active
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

include ok hk showing in
theorem display (u : Fin x.port.holders) (i : Fin x.base.slots) (n : x.base.Nonce) :
    maintains x b r k z (.display u i n) := by
  intro y hy
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]; exact ⟨ok.1,ok.2⟩
  rename_i limit
  have room := Nat.lt_of_not_ge limit
  have skip := History.skipped x .multiple b r k ok.2.2.2.2.2 room
  split at hy
  · rename_i h opened
    split at hy
    · rename_i q a he
      obtain ⟨v,w,key,en,ad,rfl,hw⟩ := (ok.1 u).2.1 i q a he
      cases Option.some.inj (key.symm.trans (Actions.unlocked x _ _ opened))
      erw [mem_support_bind_iff] at hy
      obtain ⟨⟨d,t⟩,hs,hy⟩ := hy
      rw [eq_of_mem_support_pure _ hy]
      exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,
        History.display x .multiple b r k showing hk ok.2.2.2.2.2
          (Nat.add_le_add ok.2.2.2.1 (Nat.mul_le_mul_left 4 ok.2.2.2.2.1))
          room q h en ad w hw n d t hs⟩
    · rw [eq_of_mem_support_pure _ hy]
      exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,skip⟩
  · rw [eq_of_mem_support_pure _ hy]
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,skip⟩

include pol hk showing

include ok in
theorem every (act : Move x.base x.port) : maintains x b r k z act := by
  cases act with
  | direct q => exact Actions.direct x b r k ok pol hk q
  | register u => exact Actions.register x b r k ok u
  | enroll u i m => exact Actions.enroll x b r k ok u i m
  | display u i n => exact display x b r k ok hk showing u i n
  | read a => exact Actions.read x b r k ok a
  | corrupt u => exact corruption x b r k ok pol hk u
  | verify q => exact Actions.verify x b r k ok q

theorem actual (n : Nat) (program : Program x.base x.port game.State n)
    (j : StateFor x) (ini : real x b r k j) (y : ProgramResult x.base x.port game.State)
    (hy : possible (execute x.base x.port (access x k) b (x.judge k) none n j program) y) :
    y.1 ≠ none ∧ real x b r k y.2 := by
  induction n generalizing j with
  | zero =>
    rw [possible,execute] at hy
    erw [support_map, Set.mem_image] at hy
    obtain ⟨_,_,rfl⟩ := hy
    exact ⟨by simp,ini⟩
  | succ n ih =>
    rw [possible,execute,mem_support_bind_iff] at hy
    obtain ⟨(v|⟨act,next⟩),_,hy⟩ := hy
    · rw [eq_of_mem_support_pure _ hy]
      exact ⟨by simp,ini⟩
    · erw [mem_support_bind_iff] at hy
      obtain ⟨⟨w,t⟩,ht,hy⟩ := hy
      have inv : real x b r k t := every x b r k ini pol hk showing act (w,t) ht
      change y ∈ support (if t.journal.stopped then pure (none,t) else _) at hy
      rw [inv.2.1,ite_eq_right (by decide : ¬ false = true)] at hy
      exact ih (next w) t inv hy

omit pol hk showing in
theorem initial : real x b r k (start x.base x.port) := by
  refine ⟨?_,rfl,?_,Nat.zero_le _,Nat.zero_le _,History.init x .multiple b r k⟩
  · simp [start,allowed]
  · simp [start,Service.start]

omit pol hk showing in
theorem eager_law : x.eager .multiple b k = drop x <$> joint x b k none := by
  rw [Installation.eager,Issuer.Multiple.run,Functor.map_map]

theorem eager : Stage.eagerOk x .multiple b r k := by
  intro y hy
  have full := hy
  rw [eager_law,possible,support_map] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  obtain ⟨returned,_,_,issued,reads,checks,shows,account⟩ :=
    actual x b r k pol hk showing x.depth (x.controller (x.publish k)) _ (initial x b r k) t ht
  have used : History.active x .multiple b k t.2.journal.visits := fun _ h => ⟨_,full,h⟩
  obtain ⟨size,cost⟩ := account used
  exact ⟨returned,History.lift (Nat.add_le_add
    (Nat.add_le_add reads (Nat.mul_le_mul_left 4 checks))
    (Nat.mul_le_mul_left _ shows)) size,issued,cost.trans (History.later .multiple b r shows)⟩

end

end CredProofs.Security.Issuer.Active
