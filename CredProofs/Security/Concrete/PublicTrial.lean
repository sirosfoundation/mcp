import CredProofs.Security.Concrete.VisibleReplay

/-! App. D.C–D. The provider reporter can search without evaluating the original private issuer test. Removing that test preserves all reports on accepted originals and can only increase the charged events. -/
namespace CredProofs.Security.Concrete.PublicTrial
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Concrete.VisibleReplay
noncomputable section
variable {A W : Type} {o : Oracle A W}
    (r : Replay A W o) (sh : W → Law (List W))

def free : Replay A W o := {r with structureOK := fun _ _ _ => True}

/-- The analysis keeps the true prefix. The search itself cannot read its journal. -/
theorem hides (x : r.Context) (w : r.Words) (i : Fin r.M) :
    (free r).find sh x w i =
    (visible r x.1.issuer x.1.state x.1.table).find sh
      (⟨x.1.issuer,x.1.state,x.1.table,[]⟩,x.2.1,x.2.2) w i := by
  rcases x with ⟨h,n,c⟩
  let z : r.Context := (h,n,c)
  let y : r.Context := (⟨h.issuer,h.state,h.table,[]⟩,n,c)
  let u := visible r h.issuer h.state h.table
  have eq : (free r).search z w i = u.search y w i :=
    funext fun j => funext fun l => erase (free r) h n c w l i j
  have loc : u.location (u.run y w) i = (free r).location ((free r).run z w) i := rfl
  change (free r).find sh z w i = u.find sh y w i
  simp only [Replay.find]
  rw [loc,eq]
  cases (free r).location ((free r).run z w) i <;> rfl

theorem upper (event : r.Trial → Prop)
    (nonePaid : ∀ x y, ¬event ((x,y),fun _ => (none,0))) :
    probability (r.trials sh) event ≤ probability ((free r).trials sh) event := by
  simp only [probability,Replay.trials]
  erw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun x => mul_le_mul' le_rfl ?_
  erw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
  by_cases ok : r.accepts x (r.run x w)
  · have eq : r.find sh x w = (free r).find sh x w := by
      funext i
      exact (on_accept r sh x.1 x.2.1 x.2.2 w ok i).trans (hides r sh x w i).symm
    rw [eq]
    exact le_rfl
  · refine (prEvent_mono_of_support _ _ (fun _ => False) ?_).trans (by simp)
    intro z hz h
    rw [mem_support_bind_iff] at hz
    obtain ⟨t,ht,eq⟩ := hz
    rw [eq_of_mem_support_pure _ eq,funext (on_reject r sh x.1 x.2.1 x.2.2 w ok t ht)] at h
    exact nonePaid _ _ h

end

end CredProofs.Security.Concrete.PublicTrial
