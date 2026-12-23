import CredProofs.Security.Issuer.Active
import CredProofs.Security.Holders.Middle

/-! §VII.C. Record the display cost on the actual journal. No charge for a blocked show or earlier corruption. -/
namespace CredProofs.Security.Issuer.Ledger
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Holders Holders.Batch Schemes.Multiple Schemes.Roster
open Issuer.Multiple Issuer.Roster
variable (a : x.Aux)

abbrev hybrid := Middle.hybrid x.base (access x k) (sim x k a)

def fee (q : x.base.Request) (n : x.base.Nonce) (t : Table A W) : Cost := by
  classical
  exact if x.live .multiple b k q n t then x.price r k q n t else ⊤

def due (z : StateFor x) := (z.journal.visits.map fun v => fee x b r k v.1 v.2.1 v.2.2).sum

def compatible (z : StateFor x) (m : Move x.base x.port) :=
  ∃ price : Cost, distance (step x.base x.port (access x k) b (x.judge k) none z m)
    (step x.base x.port (hybrid x k a) b (x.judge k) none z m) ≤ price ∧
  ∀ y, possible (step x.base x.port (access x k) b (x.judge k) none z m) y →
    due x b r k y.2 = due x b r k z + price

variable {z : StateFor x} (ok : real x b r k z)
theorem free (m : Move x.base x.port)
    (eq : step x.base x.port (hybrid x k a) b (x.judge k) none z m =
      step x.base x.port (access x k) b (x.judge k) none z m)
    (fixed : ∀ y, possible (step x.base x.port (access x k) b (x.judge k) none z m) y →
      y.2.journal.visits = z.journal.visits) : compatible x b r k a z m := by
  refine ⟨0,by rw [eq,distance_self],fun y hy => ?_⟩
  simp [due,fixed y hy]

include ok in
theorem released (u : Fin x.port.holders) : compatible x b r k a z (.corrupt u) := by
  refine free x b r k a _ (Middle.same _ _ _ _ _ _ _) ?_
  intro y hy
  change possible (release x.base x.port (access x k) b z u) y at hy
  cases key : (z.accounts u).key with
  | none =>
    rw [no_key _ _ _ _ _ _ key] at hy
    rw [eq_of_mem_support_pure _ hy]
  | some h =>
    cases cache : (z.accounts u).cached with
    | some xs =>
      obtain ⟨ys,he⟩ := (ok.1 u).2.2 xs cache
      rw [he] at cache
      rw [cached _ _ _ _ _ _ h key ys cache] at hy
      rw [eq_of_mem_support_pure _ hy]
    | none =>
      by_cases room : (roster x.base (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt
      · obtain ⟨ys,eq,_⟩ := content x k _ (ok.1 u)
        rw [granted _ _ _ _ _ _ h key cache room,eq,filled,map_pure] at hy
        rw [eq_of_mem_support_pure _ hy]
        rfl
      · rw [denied _ _ _ _ _ _ h key cache (Nat.lt_of_not_ge room)] at hy
        rw [eq_of_mem_support_pure _ hy]

include ok in
theorem visit (showing : x.shows .multiple b r) (hk : possible x.keys k)
    (old : Option game.Row) (ha : possible (x.registration.auxiliary k) (some (old,a)))
    (u : Fin x.port.holders) (i : Fin x.base.slots) (n : x.base.Nonce) :
    compatible x b r k a z (.display u i n) := by
  classical
  by_cases limit : z.journal.displays ≥ b.shows
  · apply free x b r k a _ (by simp [step,limit])
    intro y hy; simp [possible,step,limit] at hy; subst y; rfl
  cases opened : available (z.accounts u) with
  | none =>
    apply free x b r k a _ (by simp [step,limit,opened])
    intro y hy; simp [possible,step,limit,opened] at hy; subst y; rfl
  | some h =>
    cases e : (z.accounts u).live i with
    | none =>
      apply free x b r k a _ (by simp [step,limit,opened,e])
      intro y hy; simp [possible,step,limit,opened,e] at hy; subst y; rfl
    | some t =>
      obtain ⟨q,y⟩ := t
      obtain ⟨v,w,key,en,ad,rfl,hw⟩ := (ok.1 u).2.1 i q y e
      cases Option.some.inj (key.symm.trans (Actions.unlocked x _ _ opened))
      refine ⟨fee x b r k q n z.journal.table,?_,?_⟩
      · simp only [step,limit,↓reduceIte,opened,e,fee]
        split
        · rename_i reached
          exact (distance_bind_le_of_common_kernel (x.showAt k q h w n z.journal.table)
            (x.notice (x.publish k) a q n z.journal.table) _).trans
            (((showing k hk).2.2 old a ha).2 q h en ad w hw n z.journal.table reached)
        · exact le_top
      · intro t ht
        simp only [possible,step,limit,↓reduceIte,opened,e] at ht
        erw [mem_support_bind_iff] at ht
        obtain ⟨⟨_,_⟩,_,ht⟩ := ht
        rw [eq_of_mem_support_pure _ ht]
        simp [due]

end

end CredProofs.Security.Issuer.Ledger
