import CredProofs.Security.Issuer.Single

/-! §VII.C. Restore the visits for the cost and project the same state and log for the reporter. -/
namespace CredProofs.Security.Issuer.Views
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Service Stage Single
variable (one : p ≠ Profile.multiple)
def strategy : (x.service k).Strategy game.State x.depth := x.plan (x.publish k)
def standardRun (a : Option x.Aux) : Law (Z x k) :=
  (x.service k).execute (p.limits b) (a.map (x.simulation k)) x.depth
    (x.service k).start (strategy x k)
def convert (z : Z x k) : Terminal x :=
  let j := z.2
  (z.1,⟨j.cells,j.table,j.entitled,j.successes,j.trail,j.direct,j.corrupt,j.reads,
      j.displays,j.calls,j.stopped,j.visits,j.shown⟩)

include one
theorem chosen (a : Option x.Aux) :
    x.run p b k a =
      (fun z => (convert x k z,0)) <$> x.single p b k (a.map (x.simulation k)) x.depth
        (x.service k).start (strategy x k) := by
  simp only [Installation.run,one,↓reduceIte,bind_pure_comp]
  rfl

theorem projected {Y : Type} (f : Terminal x → Y)
    (erase : ∀ z, f (convert x k (zero x k z)) = f (convert x k z)) (a : Option x.Aux) :
    (fun z => f z.1) <$> x.run p b k a =
    (fun z => f (convert x k z)) <$> standardRun x p b k a := by
  rw [chosen x p b k one,Functor.map_map]
  have h := congrArg (fun q => (fun z => f (convert x k z)) <$> q)
    (law x p b k (a.map (x.simulation k)) x.depth (strategy x k) (x.service k).start 0)
  simp only [Functor.map_map,erase] at h
  exact h

theorem visible (a : Option x.Aux) :
    view x p b k a = (x.service k).observe <$> standardRun x p b k a :=
  projected x p b k one x.base.observe (fun _ => rfl) a

theorem fees :
    weight x p b r k =
      (x.service k).charge (p.limits b) (strategy x k) (x.price r k) := by
  have E := projected x p b k one (cost x r k) (fun _ => rfl) none
  have h := congrArg (fun q => mean q id) E
  simp only [under_map] at h
  rw [weight,Installation.eager,under_map]
  exact h

def shadow (z : Terminal x) := (z.1,z.2.table,z.2.entitled,z.2.visits)

theorem support_left (z : Terminal x) (h : possible (x.eager p b k) z) :
    ∃ t, possible (standardRun x p b k none) t ∧
      shadow x (convert x k t) = shadow x z := by
  have eq : shadow x <$> x.eager p b k =
      (fun z => shadow x (convert x k z)) <$> standardRun x p b k none := by
    rw [Installation.eager,Functor.map_map]
    exact projected x p b k one (shadow x) (fun _ => rfl) none
  have v : shadow x z ∈ support (shadow x <$> x.eager p b k) :=
    by rw [support_map]; exact ⟨z,h,rfl⟩
  rw [eq,support_map] at v
  exact v

theorem reachable (q : x.base.Request) (n : x.base.Nonce) (t : Table A W)
    (h : (x.service k).liveAt (p.limits b) (strategy x k) q n t) :
    x.live p b k q n t := by
  obtain ⟨z,hz,h⟩ := h
  have v : shadow x (convert x k z) ∈ support
      ((fun z => shadow x (convert x k z)) <$> standardRun x p b k none) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [← projected x p b k one (shadow x) (fun _ => rfl) none,support_map] at v
  obtain ⟨s,hs,eq⟩ := v
  refine ⟨s.1,?_,?_⟩
  · rw [possible,Installation.eager,support_map]
    exact ⟨s,hs,rfl⟩
  · have hs : s.1.2.visits = z.2.visits := congrArg (fun a => a.2.2.2) eq
    rw [hs]; exact h

theorem close_single (a : x.Aux) (ok : x.shows p b r)
    (hk : possible x.keys k) (old : Option game.Row)
    (ha : possible (x.registration.auxiliary k) (some (old,a))) :
    (x.service k).displayBound (p.limits b) (strategy x k) (x.simulation k a)
      (x.price r k) :=
  fun m q h hm ad sig hs n t live =>
    ((ok k hk).2.2 old a ha).2 q h
      (by simp only [Installation.enrolled,one,↓reduceIte]; exact ⟨m,hm⟩)
      ad sig hs n t (reachable x p b k one q n t live)

end

end CredProofs.Security.Issuer.Views
