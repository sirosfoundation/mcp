import CredProofs.Security.Concrete.Footprint

/-! §VII.A–B. An early refusal preserves the prior. A late refusal preserves the two actual replies. On release the verifier uses the same table. -/
namespace CredProofs.Security.Concrete.ThreeReads
open OracleComp ENNReal Schemes Primitives

noncomputable section
open Concrete.Footprint Concrete.Writes
variable {A W : Type} (o : Oracle A W) (t : Table A W) (a : Fin 3 → A)

abbrev Trial (A W : Type) := Option (Fin 3 → W) × Table A W
variable (before : Prop) (afterTwo : W → W → Prop)

open scoped Classical in
def run : Law (Trial A W) :=
  if before then do
    let (x,u) ← o.step t (a 0)
    let (y,v) ← o.step u (a 1)
    if afterTwo x y then do
      let (z,q) ← o.step v (a 2)
      return (some ![x,y,z],q)
    else return (none,v)
  else pure (none,t)

theorem cached (w : Fin 3 → W) (hit : ∀ i, t (a i) = some (w i)) :
    run o t a True (fun _ _ => True) = pure (some w,t) := by
  have vec : ![w 0,w 1,w 2] = w := by funext i; fin_cases i <;> rfl
  simp only [run,ite_true,Oracle.step,Oracle.lookup,hit,pure_bind,vec]

theorem settled (z : Trial A W) (ht : Oracle.consistent t)
    (seen : possible (run o t a before afterTwo) z) :
    adds t z.2 3 ∧ ∀ w, z.1 = some w →
      before ∧ afterTwo (w 0) (w 1) ∧ ∀ i, z.2 (a i) = some (w i) := by
  by_cases pre : before
  · simp only [run,ite_eq_left pre,possible,mem_support_bind_iff,Prod.exists] at seen
    obtain ⟨x,u,hu,y,v,hv,se⟩ := seen
    have hu' := entry o ht _ _ hu
    have hv' := entry o hu' _ _ hv
    have old := fun i r (h : t i = some r) =>
      (Four.step _ hv).1 _ _ ((Four.step _ hu).1 i r h)
    split at se
    · rename_i post
      rw [mem_support_bind_iff] at se
      obtain ⟨⟨d,q⟩,hq,he⟩ := se
      rw [eq_of_mem_support_pure _ he]
      refine ⟨⟨⟨entry o hv' _ _ hq,fun i r h => (Four.step _ hq).1 _ _ (old i r h)⟩,
        List.ofFn a,by simp,?_⟩,?_⟩
      · intro i miss found
        rw [List.mem_ofFn]
        by_contra no
        have ne : ∀ j, i ≠ a j := fun j e => no ⟨j,e.symm⟩
        change (q i).isSome at found
        rw [unaffected o _ _ _ hq (ne 2),unaffected o _ _ _ hv (ne 1),
          unaffected o _ _ _ hu (ne 0),miss] at found
        contradiction
      · intro w e
        cases Option.some.inj e
        refine ⟨pre,post,?_⟩
        intro i
        fin_cases i
        · exact (Four.step _ hq).1 _ _ ((Four.step _ hv).1 _ _ (Four.step _ hu).2)
        · exact (Four.step _ hq).1 _ _ (Four.step _ hv).2
        · exact (Four.step _ hq).2
    · rw [eq_of_mem_support_pure _ se]
      refine ⟨⟨⟨hv',old⟩,[a 0,a 1],by simp,?_⟩,fun _ e => nomatch e⟩
      intro i miss found
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      by_contra no
      have ne := not_or.mp no
      change (v i).isSome at found
      rw [unaffected o _ _ _ hv ne.2,unaffected o _ _ _ hu ne.1,miss] at found
      contradiction
  · rw [run,ite_eq_right pre] at seen
    rw [eq_of_mem_support_pure _ seen]
    exact ⟨empty _ _ ht,fun _ e => nomatch e⟩
end

end CredProofs.Security.Concrete.ThreeReads
