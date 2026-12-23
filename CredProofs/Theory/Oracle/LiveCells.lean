import CredProofs.Theory.Oracle.Journal
import CredProofs.Lemmas.Probability.Expectation

/-! §V.D. Charge only actual visits. The cover counts every attempted read and every allocated display cell. -/
namespace CredProofs.Theory.Oracle.LiveCells
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)

open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {n : Nat} (p : s.Strategy X n)
    (ε : s.Request → s.Nonce → Table A W → Cost)

def valid : s.Slot → Prop
  | .live q x pending => (∃ m, possible (s.enroll m) (q,x)) ∧ s.admitted q = true ∧
    ∃ a, pending = some a ∧ possible (s.issue q) (some a)
  | _ => True

def access (j : s.Journal) : Prop :=
  j.reads ≤ b.reads ∧ j.displays ≤ b.displays ∧
  (s.growth b p → (∀ v ∈ j.visits, s.liveAt b p v.1 v.2.1 v.2.2) →
    Replay.cover (j.reads + b.growth*j.displays) (fun a => (j.table a).isSome))

def good (j : s.Journal) : Prop := (∀ i, valid s (j.cells i)) ∧ access s b p j

def recorded (j : s.Journal) : Cost := by
  classical
  exact (j.visits.map fun v => if s.liveAt b p v.1 v.2.1 v.2.2 then ε v.1 v.2.1 v.2.2 else ⊤).sum

theorem initial : good s b p s.start := by
  refine ⟨fun _ => trivial, Nat.zero_le _,Nat.zero_le _,fun _ _ => ⟨[], Nat.zero_le _,?_⟩⟩
  intro x h
  simp [start] at h

theorem updated {j : s.Journal} (hj : good s b p j) (i : Fin s.slots) {v : s.Slot}
    (h : valid s v) : ∀ r, valid s (Function.update j.cells i v r) := by
  intro r
  by_cases e : r = i
  · simpa [e] using h
  · simpa [Function.update_of_ne e] using hj.1 r

theorem read_next {j : s.Journal} (hj : good s b p j) (room : j.reads < b.reads)
    (a : A) (w : W) (t : Table A W) (hv : possible (o.step j.table a) (w,t)) :
    good s b p {j with table := t,reads := j.reads + 1} := by
  refine ⟨hj.1,room,hj.2.2.1,fun grow ok => ?_⟩
  obtain ⟨l,len,all⟩ := hj.2.2.2 grow ok
  refine ⟨a :: l,?_,?_⟩
  · simp only [List.length_cons]
    omega
  · intro x hx
    by_cases h : x = a
    · exact List.mem_cons.mpr (.inl h)
    refine List.mem_cons.mpr (.inr (all x ?_))
    change (t x).isSome = true at hx
    unfold possible Primitives.Oracle.step at hv
    split at hv
    · have he := eq_of_mem_support_pure _ hv
      cases he
      exact hx
    · erw [mem_support_bind_iff] at hv
      obtain ⟨_,_,hv⟩ := hv
      have he := eq_of_mem_support_pure _ hv
      cases he
      let := o.equal
      simpa only [Function.update_of_ne h] using hx

theorem show_next {j : s.Journal} (hj : good s b p j) (room : j.displays < b.displays)
    (q : s.Request) (x : s.Secret) (a : s.Credential) (u : s.Nonce)
    (m : s.Input) (hm : possible (s.enroll m) (q,x)) (ha : s.admitted q = true)
    (hv : possible (s.issue q) (some a))
    (y : s.Notice) (t : Table A W) (hs : possible (s.display q x a u j.table) (y,t)) :
    good s b p {j with
      table := t, displays := j.displays + 1,
      trail := j.trail ++ [u], visits := j.visits ++ [(q,u,j.table)],shown := j.shown ++ [y]} := by
  refine ⟨hj.1,hj.2.1,room,fun grow ok => ?_⟩
  have reached := ok (q,u,j.table) (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨l,len,all⟩ := hj.2.2.2 grow (fun v hi => ok v (List.mem_append_left _ hi))
  obtain ⟨_,r,lr,fresh⟩ := grow m q x hm ha a hv u j.table reached (y,t) hs
  refine ⟨l ++ r,?_,?_⟩
  · simp only [List.length_append,Nat.mul_succ]
    omega
  · intro z hz
    cases hx : j.table z with
    | none => exact List.mem_append_right _ (fresh z hx hz)
    | some w => exact List.mem_append_left _ (all z (by simp [hx]))

def mixed (j : s.Journal) (a : s.Action) : Law (s.Reply × s.Journal) :=
  match a with
  | .display i u => s.step b (some sim) j (.display i u)
  | other => s.step b none j other

def compatible (j : s.Journal) (a : s.Action) : Prop :=
  ∃ price : Cost, distance (s.step b none j a) (mixed s b sim j a) ≤ price ∧
    ∀ z, possible (s.step b none j a) z →
      good s b p z.2 ∧ recorded s b p ε z.2 = recorded s b p ε j + price

theorem identical {j : s.Journal} (a : s.Action) (same : mixed s b sim j a = s.step b none j a)
    (inv : ∀ z, possible (s.step b none j a) z → good s b p z.2 ∧ z.2.visits = j.visits) :
    compatible s b sim p ε j a := by
  refine ⟨0, by rw [same,distance_self],fun z hz => ?_⟩
  obtain ⟨h,e⟩ := inv z hz
  exact ⟨h,by simp [recorded,e]⟩

theorem enrollment {j : s.Journal} (hj : good s b p j) (i : Fin s.slots) (m : s.Input) :
    compatible s b sim p ε j (.reserve i m) := by
  apply identical s b sim p ε _ rfl
  intro z hz
  have fail := updated s b p hj i (v := .failed) trivial
  change possible (s.reserve none j i m) z at hz
  unfold possible reserve at hz
  split at hz
  · erw [mem_support_bind_iff] at hz
    obtain ⟨⟨q,x⟩,hm,hz⟩ := hz
    cases ha : s.admitted q
    · simp [ha] at hz
      subst z
      exact ⟨⟨fail,hj.2⟩,rfl⟩
    · simp only [ha,Bool.not_true,Bool.false_eq_true,↓reduceIte,sign,bind_assoc,pure_bind] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨_|a,hv,hz⟩ := hz
      · have he := eq_of_mem_support_pure _ hz
        subst z
        exact ⟨⟨fail,hj.2⟩,rfl⟩
      · have he := eq_of_mem_support_pure _ hz
        subst z
        have h := updated s b p hj i (v := .live q x (some a)) ⟨⟨m,hm⟩,ha,a,rfl,hv⟩
        exact ⟨⟨h,hj.2⟩,rfl⟩
  · have he := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨hj,rfl⟩

theorem visit (price : s.displayBound b p sim ε) {j : s.Journal} (hj : good s b p j)
    (i : Fin s.slots) (u : s.Nonce) : compatible s b sim p ε j (.display i u) := by
  classical
  by_cases cap : j.displays ≥ b.displays
  · apply identical s b sim p ε _ (by simp [mixed,step,cap])
    intro z hz
    simp [possible,step,cap] at hz
    subst z
    exact ⟨hj,rfl⟩
  have room := Nat.lt_of_not_ge cap
  have paid : good s b p {j with displays := j.displays+1, trail := j.trail ++ [u]} := by
    refine ⟨hj.1,hj.2.1,room,fun grow ok => ?_⟩
    obtain ⟨l,len,h⟩ := hj.2.2.2 grow ok
    exact ⟨l,by simp only [Nat.mul_succ]; omega,h⟩
  rcases hc : j.cells i with f|⟨q,x,a⟩|⟨x,a⟩
  · apply identical s b sim p ε _ (by simp [mixed,step,cap,hc])
    intro z hz
    simp [possible,step,cap,hc] at hz
    subst z
    exact ⟨paid,rfl⟩
  · have authentic := hj.1 i
    rw [hc,valid] at authentic
    obtain ⟨⟨m,hm⟩,ha,v,rfl,hv⟩ := authentic
    refine ⟨if s.liveAt b p q u j.table then ε q u j.table else ⊤,?_,?_⟩
    · simp only [mixed,step,cap,↓reduceIte,hc]
      split
      · rename_i h
        exact (distance_bind_le_of_common_kernel (s.display q x v u j.table)
          (sim.notice q u j.table) _).trans (price m q x hm ha v hv u j.table h)
      · exact le_top
    · intro z hz
      simp only [possible,step,cap,↓reduceIte,hc] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨⟨y,t⟩,hs,hz⟩ := hz
      have he := eq_of_mem_support_pure _ hz
      subst z
      refine ⟨show_next s b p hj room q x v u m hm ha hv y t hs,?_⟩
      simp [recorded]
  · apply identical s b sim p ε _ (by simp [mixed,step,cap,hc])
    intro z hz
    simp [possible,step,cap,hc] at hz
    subst z
    exact ⟨paid,rfl⟩

theorem each (price : s.displayBound b p sim ε) {j : s.Journal} (hj : good s b p j)
    (a : s.Action) : compatible s b sim p ε j a := by
  rcases a with q|⟨i,m⟩|⟨i,n⟩|a|i
  · apply identical s b sim p ε _ rfl
    intro z hz
    simp only [possible,step] at hz
    split at hz
    · have he := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨hj,rfl⟩
    · split at hz
      · have he := eq_of_mem_support_pure _ hz
        subst z
        exact ⟨hj,rfl⟩
      · simp only [sign,bind_assoc,pure_bind] at hz
        erw [mem_support_bind_iff] at hz
        obtain ⟨_,_,hz⟩ := hz
        have he := eq_of_mem_support_pure _ hz
        subst z
        exact ⟨hj,rfl⟩
  · exact enrollment s b sim p ε hj i m
  · exact visit s b sim p ε price hj i n
  · apply identical s b sim p ε _ rfl
    intro z hz
    simp only [possible,step] at hz
    split at hz
    · have he := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨hj,rfl⟩
    · rename_i room
      erw [mem_support_bind_iff] at hz
      obtain ⟨⟨w,t⟩,hv,hz⟩ := hz
      have he := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨read_next s b p hj (Nat.lt_of_not_ge room) a w t hv,rfl⟩
  · apply identical s b sim p ε _ rfl
    intro z hz
    change possible (s.release b j i) z at hz
    unfold possible release at hz
    split at hz
    · have he := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨hj,rfl⟩
    · rename_i q x a hc
      have authentic := hj.1 i
      rw [hc,valid] at authentic
      obtain ⟨_,_,w,rfl,_⟩ := authentic
      split at hz
      · have he := eq_of_mem_support_pure _ hz
        subst z
        exact ⟨hj,rfl⟩
      · simp at hz
        subst z
        exact ⟨⟨updated s b p hj i (v := .disclosed x w) trivial,hj.2⟩,rfl⟩
    · have he := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨hj,rfl⟩

end

end CredProofs.Theory.Oracle.LiveCells
