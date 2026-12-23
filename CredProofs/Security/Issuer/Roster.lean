import CredProofs.Security.Issuer.Multiple

/-! §VII.C. Track a real reservation, its holder draw, all admitted credentials and each entitled row. -/
namespace CredProofs.Security.Issuer.Roster
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Holders Holders.Batch Schemes.Multiple Schemes.Roster
open Issuer.Multiple
abbrev StateFor := State x.base x.port
abbrev Result := Response x.base x.port

def allowed (a : Bank x.base) : Prop :=
  (∀ h, a.key = some h → possible x.port.fresh h) ∧
  (∀ i q y, a.live i = some (q,y) →
    ∃ h w, a.key = some h ∧ x.enrolled .multiple q h ∧
      x.admission (x.publish k) q = true ∧ y = some w ∧ possible (x.issue k q) (some w)) ∧
  ∀ xs, a.cached = some xs → ∃ ys, xs = saved x.base ys

def real (z : StateFor x) : Prop :=
  (∀ u, allowed x k (z.accounts u)) ∧ z.journal.stopped = false ∧
  (∀ q ∈ z.journal.entitled, game.issued (x.publish k) (x.row q)) ∧
  z.journal.reads ≤ b.reads ∧ z.checks ≤ b.verify ∧
  History.trace x .multiple b r k (z.journal.reads + 4*z.checks) z.journal.displays
    z.journal.table z.journal.visits
def maintains (z : StateFor x) (a : Move x.base x.port) :=
  ∀ y, possible (step x.base x.port (access x k) b (x.judge k) none z a) y →
    real x b r k y.2
variable {z : StateFor x} (ok : real x b r k z)
  (pol : x.policy .multiple b) (hk : possible x.keys k)

theorem content (a : Bank x.base) (ok : allowed x k a) :
    ∃ ys, roster x.base a = saved x.base ys ∧
      ∀ y ∈ ys, x.admission (x.publish k) y.2.1 = true ∧
        possible (x.issue k y.2.1) (some y.2.2) := by
  let xs := roster x.base a
  have full : ∀ t ∈ xs, x.admission (x.publish k) t.2.1 = true ∧
      ∃ w, t.2.2 = some w ∧ possible (x.issue k t.2.1) (some w) := by
    intro t ht
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp ht
    obtain ⟨⟨q,y⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,w,_,_,ad,hy,hw⟩ := ok.2.1 i q y eq
    exact ⟨ad,w,hy,hw⟩
  change ∃ ys, xs = _ ∧ _
  clear_value xs
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨ad,w,hy,hw⟩ := full t List.mem_cons_self
    obtain ⟨ys,he,hv⟩ := ih (fun y h => full y (List.mem_cons_of_mem _ h))
    refine ⟨(t.1,t.2.1,w)::ys,?_,?_⟩
    · rw [he]; unfold saved; rw [List.map_cons,← hy]
    · intro v h
      rcases List.mem_cons.mp h with eq|tail
      · subst v; exact ⟨ad,hw⟩
      exact hv v tail

include ok in
theorem put (u : Fin x.port.holders) (a : Bank x.base) (h : allowed x k a) :
    ∀ v, allowed x k (Function.update z.accounts u a v) := by
  intro v
  by_cases eq : v = u
  · simpa only [eq,Function.update_self] using h
  · simpa only [Function.update_of_ne eq] using ok.1 v

include ok pol hk in
theorem corruption (u : Fin x.port.holders) : maintains x b r k z (.corrupt u) := by
  intro y hy
  change possible (release x.base x.port (access x k) b z u) y at hy
  have active := ok.1 u
  cases key : (z.accounts u).key with
  | none =>
    rw [no_key _ _ _ _ _ _ key] at hy
    rw [eq_of_mem_support_pure _ hy]
    exact ok
  | some h =>
    cases cache : (z.accounts u).cached with
    | some xs =>
      obtain ⟨ys,he⟩ := active.2.2 xs cache
      rw [he] at cache
      rw [cached _ _ _ _ _ _ h key ys cache] at hy
      rw [eq_of_mem_support_pure _ hy]
      exact ok
    | none =>
      by_cases room : (roster x.base (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt
      · obtain ⟨ys,eq,valid⟩ := content x k _ active
        rw [granted _ _ _ _ _ _ h key cache room,eq,filled,map_pure] at hy
        rw [eq_of_mem_support_pure _ hy]
        have safe : allowed x k (sealed x.base h ys) := by
          refine ⟨?_,by simp [sealed],by simp [sealed]⟩
          intro w hw
          exact active.1 w (key.trans hw)
        refine ⟨put x b r k ok u _ safe,ok.2.1,?_,ok.2.2.2⟩
        intro q hq
        rcases List.mem_append.mp hq with old|new
        · exact ok.2.2.1 q old
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp new
          exact pol.2.2.2.2 k hk _ (valid a ha).1 _ (valid a ha).2
      · rw [denied _ _ _ _ _ _ h key cache (Nat.lt_of_not_ge room)] at hy
        rw [eq_of_mem_support_pure _ hy]
        exact ok
end

end CredProofs.Security.Issuer.Roster
