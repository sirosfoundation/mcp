import CredProofs.Security.Concrete.CacheRoster
import CredProofs.Security.Issuer.Views
import CredProofs.Security.Issuer.Multiple

/-! §VII. Snapshot finiteness at all real visits in both service programs, including refusal and exhausted budgets. -/
namespace CredProofs.Security.Concrete.FiniteVisits
open OracleComp ENNReal Schemes Primitives

open Model Model.Service
variable {A W : Type} {o : Oracle A W} (s : Service o)

open Concrete.CacheVisits
theorem finite {X : Type} (b : Limits) (j : s.Journal)
    (ok : valid s j) (good : preserves s s.display) (d : Nat) (f : s.Strategy X d) (y)
    (hy : possible (s.execute b none d j f) y) : valid s y.2 := by
  induction d generalizing j y with
  | zero =>
    erw [execute,possible,support_map] at hy
    obtain ⟨_,_,rfl⟩ := hy
    exact ok
  | succ d ih =>
    rw [execute,possible,mem_support_bind_iff] at hy
    obtain ⟨_|⟨a,next⟩,_,hy⟩ := hy
    · rw [eq_of_mem_support_pure _ hy]; exact ok
    erw [mem_support_bind_iff] at hy
    obtain ⟨⟨v,u⟩,hv,hy⟩ := hy
    have hu : valid s u := actions s b j a ok good _ hv
    dsimp only at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact hu
    · exact ih u hu (next v) _ hy

open Security.Issuer
variable {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (k : x.Key)

theorem reached (q : x.base.Request) (n : x.base.Nonce) (t : Table A W)
    (good : preserves x.base (x.showAt k)) (seen : x.live p b k q n t) :
    Oracle.consistent t := by
  obtain ⟨z,hz,mem⟩ := seen
  by_cases more : p = Profile.multiple
  · subst p
    rw [Installation.eager,Issuer.Multiple.run,possible,support_map] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [support_map] at hw
    obtain ⟨u,hu,rfl⟩ := hw
    have v := CacheRoster.finite x.base x.port (Issuer.Multiple.access x k) b (x.judge k)
      (Schemes.Multiple.start x.base x.port) (init x.base) good x.depth
      (x.controller (x.publish k)) u hu
    exact v.2 (q,n,t) mem
  · let snapshot := fun t : Stage.Terminal x => t.2.visits
    have step := Views.projected x p b k more snapshot (fun _ => rfl) none
    have hv : possible (snapshot <$> x.eager p b k) z.2.visits := by
      rw [possible,support_map]
      exact ⟨z,hz,rfl⟩
    rw [Installation.eager,Functor.map_map,step,possible,support_map] at hv
    obtain ⟨u,hu,eq⟩ := hv
    rw [← eq] at mem
    have v := finite (x.service k) (p.limits b) _ (init _) good x.depth
      (Views.strategy x k) u hu
    exact v.2 (q,n,t) mem

end CredProofs.Security.Concrete.FiniteVisits
