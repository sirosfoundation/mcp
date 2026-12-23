import CredProofs.Security.Issuer.Stage

/-! §VII.B–C. Count the occupied table before each actual display, with a separate allocation for verification attempts. -/
namespace CredProofs.Security.Issuer.History
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Stage
abbrev Visits := List (x.base.Request × x.base.Nonce × Table A W)
def elapsed (n : Nat) := ((n*p.prior b+p.growth*Nat.choose n 2 : Nat) : Cost)/r
def active (vs : Visits x) := ∀ v ∈ vs, x.live p b k v.1 v.2.1 v.2.2
def debit (vs : Visits x) : Cost := (vs.map fun v => x.price r k v.1 v.2.1 v.2.2).sum
def trace (spent seen : Nat) (t : Table A W) (vs : Visits x) : Prop :=
  seen ≤ b.shows ∧ (active x p b k vs →
    cover (spent+p.growth*seen) (fun a => (t a).isSome) ∧ debit x r k vs ≤ elapsed p b r seen)

variable {spent seen : Nat} {t : Table A W} {vs : Visits x}

theorem init : trace x p b r k 0 0 (fun _ => none) [] := by
  refine ⟨Nat.zero_le _,fun _ => ⟨⟨[],Nat.zero_le _,?_⟩,?_⟩⟩
  · intro a h; contradiction
  · simp [debit]

theorem next :
    elapsed p b r (seen+1) = elapsed p b r seen + ((p.prior b+p.growth*seen : Nat) : Cost)/r := by
  unfold elapsed
  rw [← ENNReal.add_div, ← Nat.cast_add]
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  ring

theorem later {n m : Nat} (h : n ≤ m) : elapsed p b r n ≤ elapsed p b r m := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [next]; exact le_add_right ih

theorem lift {q i : Nat} {f : A → Prop} (d : q ≤ i) (h : cover q f) :
    cover i f :=
  let ⟨xs,size,all⟩ := h
  ⟨xs,size.trans d,all⟩

theorem skipped (ok : trace x p b r k spent seen t vs) (budget : seen < b.shows) :
    trace x p b r k spent (seen+1) t vs :=
  ⟨budget,fun h => ⟨lift (by rw [Nat.mul_succ]; omega) (ok.2 h).1,
    (ok.2 h).2.trans (later p b r (Nat.le_succ _))⟩⟩

theorem step (ok : trace x p b r k spent seen t vs)
    (a : A) (w : W) (s : Table A W) (hv : possible (o.step t a) (w,s)) :
    trace x p b r k (spent+1) seen s vs := by
  refine ⟨ok.1,fun h => ⟨?_,(ok.2 h).2⟩⟩
  obtain ⟨xs,len,all⟩ := (ok.2 h).1
  refine ⟨a :: xs,by rw [List.length_cons]; omega,?_⟩
  intro i hi
  by_cases same : i = a
  · exact List.mem_cons.mpr (.inl same)
  refine List.mem_cons.mpr (.inr (all i ?_))
  unfold possible Primitives.Oracle.step at hv
  split at hv
  · cases eq_of_mem_support_pure _ hv
    exact hi
  · erw [mem_support_bind_iff] at hv
    obtain ⟨_,_,hv⟩ := hv
    cases eq_of_mem_support_pure _ hv
    let := o.equal
    simpa only [Function.update_of_ne same] using hi

theorem display (conditions : x.shows p b r) (hk : possible x.keys k)
    (ok : trace x p b r k spent seen t vs) (calls : spent ≤ p.prior b)
    (room : seen < b.shows) (q : x.base.Request) (h : x.base.Secret)
    (en : x.enrolled p q h) (ad : x.admission (x.publish k) q = true)
    (a : x.base.Credential) (issued : possible (x.issue k q) (some a))
    (n : x.base.Nonce) (v : x.base.Notice) (s : Table A W)
    (he : possible (x.showAt k q h a n t) (v,s)) :
    trace x p b r k spent (seen+1) s (vs ++ [(q,n,t)]) := by
  refine ⟨room,fun live => ?_⟩
  have reached : x.live p b k q n t := live _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨heap,le⟩ := ok.2 fun u hu => live _ (List.mem_append_left _ hu)
  obtain ⟨_,add,lim,kept⟩ := (conditions k hk).1 q h en ad a issued n t reached (v,s) he
  have fee := (conditions k hk).2.1 q n t reached _ heap
  constructor
  · obtain ⟨xs,len,all⟩ := heap
    refine ⟨xs ++ add,by rw [List.length_append,Nat.mul_succ]; omega,?_⟩
    intro i hi
    cases hh : t i with
    | none => exact List.mem_append_right _ (kept i hh hi)
    | some w => exact List.mem_append_left _ (all i (by simp [hh]))
  · rw [next]
    simp only [debit,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero]
    exact add_le_add le (ENNReal.div_le_div_right (Nat.cast_le.mpr
      (fee.trans (Nat.add_le_add_right calls _))) _)

end

end CredProofs.Security.Issuer.History
