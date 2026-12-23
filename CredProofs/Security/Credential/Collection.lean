import CredProofs.Schemes.Readers

/-! §VII.C. Repeat the ordered reads against the resulting table, with prior cells and repeated keys allowed. -/
namespace CredProofs.Security.Credential.Collection
open OracleComp ENNReal Schemes Primitives

variable {A W : Type} (o : Primitives.Oracle A W) {t : Table A W}

theorem one (ht : Oracle.consistent t) (a : A) (w : W) (u : Table A W)
    (ok : possible (o.step t a) (w,u)) : Oracle.extendsTable t u ∧ u a = some w := by
  let := o.equal
  unfold possible Oracle.step at ok
  cases h : Oracle.lookup t a with
  | some v =>
    rw [h] at ok
    have e := eq_of_mem_support_pure _ ok
    cases e
    exact ⟨⟨ht,fun _ _ => id⟩,h⟩
  | none =>
    rw [h] at ok
    erw [mem_support_bind_iff] at ok
    obtain ⟨v,_,ok⟩ := ok
    have e := eq_of_mem_support_pure _ ok
    cases e
    refine ⟨⟨?_,?_⟩,Function.update_self ..⟩
    · refine (ht.insert a).subset ?_
      intro x hx
      by_cases eq : x = a
      · exact .inl eq
      · exact .inr (by simpa only [Set.mem_ofPred,Function.update_of_ne eq] using hx)
    · intro x r hr
      have ne : x ≠ a := by rintro rfl; rw [h] at hr; contradiction
      exact (Function.update_of_ne ne _ _).trans hr

theorem visits (ht : Oracle.consistent t) (xs : List A) (z : List W × Table A W)
    (h : possible (Wallet.visit o t xs) z) :
    Oracle.extendsTable t z.2 ∧ z.1.map some = xs.map z.2 := by
  induction xs generalizing t z with
  | nil =>
    have e := eq_of_mem_support_pure _ h
    subst z
    exact ⟨⟨ht,fun _ _ => id⟩,rfl⟩
  | cons a xs ih =>
    unfold possible at h
    simp only [Wallet.visit,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at h
    obtain ⟨w,u,hw,r,v,hr,rfl⟩ := h
    obtain ⟨hu,ha⟩ := one o ht a _ _ hw
    obtain ⟨hv,he⟩ := ih hu.1 _ hr
    refine ⟨⟨hv.1,fun i b h => hv.2 i b (hu.2 i b h)⟩,?_⟩
    have hit : v a = some w := hv.2 a w ha
    simp only [List.map_cons,he,hit]

theorem replay (xs : List A) (h : ∀ a ∈ xs, (t a).isSome)
    (z : List W × Table A W) (ok : possible (Wallet.visit o t xs) z) : z.2 = t := by
  induction xs generalizing z with
  | nil => exact congrArg Prod.snd (eq_of_mem_support_pure _ ok)
  | cons a xs ih =>
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp only [possible,Wallet.visit,Oracle.step,Oracle.lookup,hw,pure_bind,
      mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at ok
    obtain ⟨r,v,hr,rfl⟩ := ok
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (r,v) hr

theorem twice (ht : Oracle.consistent t) (xs : List A) (z : List W × List W × Table A W)
    (ok : possible (Readers.collect o t xs) z) :
    z.1.length = xs.length ∧ z.1 = z.2.1 ∧ Oracle.extendsTable t z.2.2 ∧
    ∀ a ∈ xs, (z.2.2 a).isSome := by
  simp only [possible,Readers.collect,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at ok
  obtain ⟨w,u,hw,r,v,hr,rfl⟩ := ok
  obtain ⟨hu,e⟩ := visits o ht _ _ hw
  change w.map some = xs.map u at e
  have hits (a) (ha : a ∈ xs) : (u a).isSome := by
    obtain ⟨b,_,hb⟩ := List.mem_map.mp (e.symm ▸ List.mem_map_of_mem (f:=u) ha :
      u a ∈ w.map some)
    rw [← hb]
    rfl
  have he : v = u := replay o xs hits _ hr
  subst v
  obtain ⟨_,eq⟩ := visits o hu.1 xs _ hr
  refine ⟨?_,?_,hu,hits⟩
  · simpa only [List.length_map] using congrArg List.length e
  · exact List.map_injective_iff.mpr (show Function.Injective (@some W) from fun _ _ h => Option.some.inj h) (e.trans eq.symm)

end CredProofs.Security.Credential.Collection
