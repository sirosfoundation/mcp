import CredProofs.Paper.Generic.AppendixC

/-! §V.B. Read positions in chronological order. Each miss takes its own word and later occurrences retain the first one. -/
namespace CredProofs.Theory.Oracle.Tape
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)

def valid (t : Table A W) (w : r.Words) (z : r.Cursor) : Prop :=
  Primitives.Oracle.extendsTable t z.2.2 ∧
  ∀ a, t a = none →
    ((∀ j, z.1 j ≠ some a) → z.2.2 a = none) ∧
    ∀ j, z.1 j = some a → (∀ h, h < j → z.1 h ≠ some a) → z.2.2 a = some (w j)

theorem initial {t : Table A W} (ht : Primitives.Oracle.consistent t) (w : r.Words) :
    valid r t w (fun _ => none,[],t) :=
  ⟨⟨ht,fun _ _ h => h⟩,fun _ h => ⟨fun _ => h,fun _ h' => by cases h'⟩⟩

theorem advance {t : Table A W} {w : r.Words} {z : r.Cursor} (hz : valid r t w z)
    (j : Fin (r.q+r.M)) (future : ∀ i, j ≤ i → z.1 i = none) (a : A) :
    valid r t w (r.answer w z j a) := by
  let := o.equal
  let v := (z.2.2 a).getD (w j)
  let t' := Function.update z.2.2 a (some v)
  have old : ∀ x u, z.2.2 x = some u → t' x = some u := by
    intro x u hu
    by_cases e : x = a
    · subst x
      simp [t',v,hu]
    · simpa only [t',Function.update_of_ne e] using hu
  refine ⟨⟨?_,fun x u h => old x u (hz.1.2 x u h)⟩,?_⟩
  · apply (hz.1.1.insert a).subset
    intro x hx
    by_cases h : x = a
    · exact Or.inl h
    · right
      change (t' x).isSome = true at hx
      change (z.2.2 x).isSome = true
      simpa only [t',Function.update_of_ne h] using hx
  · change ∀ x, t x = none → ((∀ i, Function.update z.1 j (some a) i ≠ some x) → t' x = none) ∧
      ∀ i, Function.update z.1 j (some a) i = some x →
      (∀ h, h < i → Function.update z.1 j (some a) h ≠ some x) → t' x = some (w i)
    intro x hx
    constructor
    · intro absent
      have ne : x ≠ a := by
        intro e
        exact absent j (by simp [e])
      rw [show t' x = z.2.2 x from Function.update_of_ne ne _ _]
      apply (hz.2 x hx).1
      intro i
      by_cases hi : i = j
      · simp [hi,future j le_rfl]
      · simpa only [Function.update_of_ne hi] using absent i
    · intro i he first
      by_cases eq : i = j
      · subst i
        have ha : a = x := Option.some.inj (by simpa using he)
        subst x
        have fresh : z.2.2 a = none := by
          apply (hz.2 a hx).1
          intro h
          by_cases hlt : h < j
          · simpa only [Function.update_of_ne hlt.ne] using first h hlt
          · simp [future h (le_of_not_gt hlt)]
        simp [t',v,fresh]
      · rw [Function.update_of_ne eq] at he
        have hlt : i < j := by
          by_contra! h
          rw [future i h] at he
          cases he
        apply old
        refine (hz.2 x hx).2 i he fun h hh => ?_
        simpa only [Function.update_of_ne (hh.trans hlt).ne] using first h hh

variable {I : Type} (pos : I → Fin (r.q+r.M)) (ask : I → r.Cursor → Option A)

def tick (w : r.Words) (z : r.Cursor) (i : I) :=
  match ask i z with
  | none => z
  | some a => r.answer w z (pos i) a

theorem earlier (w : r.Words) (z : r.Cursor) (l : List I) (j : Fin (r.q+r.M))
    (ne : ∀ i ∈ l, j ≠ pos i) :
    (l.foldl (tick r pos ask w) z).1 j = z.1 j := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih _ (fun h hh => ne h (List.mem_cons_of_mem _ hh))]
    unfold tick
    split
    · rfl
    · exact Function.update_of_ne (ne i List.mem_cons_self) _ _

theorem advance_list {t : Table A W} {w : r.Words}
    (l : List I) (ordered : l.Pairwise (fun i j => pos i < pos j))
    (z : r.Cursor) (hz : valid r t w z)
    (future : ∀ i ∈ l, ∀ h, pos i ≤ h → z.1 h = none) :
    valid r t w (l.foldl (tick r pos ask w) z) := by
  induction l generalizing z with
  | nil => exact hz
  | cons i l ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ordered
    rw [List.foldl_cons]
    apply ih sorted
    · unfold tick
      split
      · exact hz
      · exact advance r hz _ (future i List.mem_cons_self) _
    · intro k hk h hh
      unfold tick
      have eq := future k (List.mem_cons_of_mem _ hk) h hh
      split
      · exact eq
      · exact (Function.update_of_ne ((lt k hk).trans_le hh).ne' _ _).trans eq

theorem point (w : r.Words) (z : r.Cursor) {l : List I}
    (ordered : l.Pairwise (fun i j => pos i < pos j)) {i : I} (hi : i ∈ l)
    (a : A) (ha : ∀ t, ask i t = some a) :
    (l.foldl (tick r pos ask w) z).1 (pos i) = some a := by
  induction l generalizing z with
  | nil => cases hi
  | cons h l ih =>
    rw [List.foldl_cons]
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [earlier r pos ask w _ l _ (fun j hj => (lt j hj).ne)]
      simp [tick,ha,answer]
    · exact ih _ sorted hi

theorem agree (w v : r.Words) (z : r.Cursor) {l : List I}
    (ordered : l.Pairwise (fun i j => pos i < pos j)) {i : I} (hi : i ∈ l)
    (same : ∀ h, h < pos i → w h = v h) :
    (l.foldl (tick r pos ask w) z).1 (pos i) = (l.foldl (tick r pos ask v) z).1 (pos i) := by
  induction l generalizing z with
  | nil => cases hi
  | cons h l ih =>
    simp only [List.foldl_cons]
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [earlier r pos ask w _ l _ (fun j hj => (lt j hj).ne),
        earlier r pos ask v _ l _ (fun j hj => (lt j hj).ne)]
      unfold tick
      split
      · rfl
      · simp [answer]
    · have eq : tick r pos ask w z h = tick r pos ask v z h := by
        simp only [tick,answer,same _ (lt _ hi)]
      rw [eq]
      exact ih _ sorted hi

theorem earlier_all (w v : r.Words) (z : r.Cursor) (l : List I)
    (same : ∀ i ∈ l, w (pos i) = v (pos i)) :
    l.foldl (tick r pos ask w) z = l.foldl (tick r pos ask v) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    have eq : tick r pos ask w z i = tick r pos ask v z i := by
      simp only [tick,answer,same i List.mem_cons_self]
    rw [List.foldl_cons,List.foldl_cons,eq]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem _ hk))

theorem positions {n : Nat} {f : Fin n → Fin (r.q+r.M)} (hf : StrictMono f) :
    (List.finRange n).Pairwise (fun i j => f i < f j) := by
  exact (List.sortedLT_finRange n).pairwise.imp (fun h => hf h)

def requests (x : r.Context) (i : Fin r.q) (z : r.Cursor) :=
  r.ask x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1

def checks (x : r.Context) (w : r.Words) (i : Fin r.M) (_ : r.Cursor) :=
  some (r.address (r.run x w).1 i)

def full (x : r.Context) (w : r.Words) :=
  (List.finRange r.M).foldl (tick r (Fin.natAdd r.q) (checks r x w) w) (r.prover x w)

theorem before (i : Fin r.q) (j : Fin r.M) :
    Fin.castAdd r.M i < Fin.natAdd r.q j := by
  change i.val < r.q + j.val
  omega

theorem whole (x : r.Context) (w : r.Words) (ht : Primitives.Oracle.consistent x.1.table) :
    valid r x.1.table w (full r x w) := by
  apply advance_list r (Fin.natAdd r.q) (checks r x w)
    _ (positions r (Fin.strictMono_natAdd r.q))
  · exact advance_list r (Fin.castAdd r.M) (requests r x) _
      (positions r (Fin.strictMono_castAdd r.M)) _ (initial r ht w) (by intros; rfl)
  · intro j _ h hh
    exact earlier r (Fin.castAdd r.M) (requests r x) w (fun _ => none,[],x.1.table)
      (List.finRange r.q) h (fun i _ => ((before r i j).trans_le hh).ne')

theorem verify_position (x : r.Context) (w : r.Words) (i : Fin r.M) :
    (r.run x w).2.1 (Fin.natAdd r.q i) = some (r.address (r.run x w).1 i) :=
  point r (Fin.natAdd r.q) (checks r x w) w (r.prover x w)
    (positions r (Fin.strictMono_natAdd r.q)) (List.mem_finRange i) _ (fun _ => rfl)

theorem stable (x : r.Context) (v w : r.Words) (j : Fin (r.q+r.M))
    (same : ∀ h, h < j → v h = w h) :
    (r.run x v).2.1 j = (r.run x w).2.1 j := by
  cases j using Fin.addCases with
  | left i =>
    change (full r x v).1 _ = (full r x w).1 _
    unfold full
    rw [earlier r _ _ v _ _ _ (fun a _ => (before r i a).ne),
      earlier r _ _ w _ _ _ (fun a _ => (before r i a).ne)]
    exact agree r (Fin.castAdd r.M) (requests r x) v w (fun _ => none,[],x.1.table)
      (positions r (Fin.strictMono_castAdd r.M)) (List.mem_finRange i) same
  | right i =>
    have hp : r.prover x v = r.prover x w :=
      earlier_all r (Fin.castAdd r.M) (requests r x) v w (fun _ => none,[],x.1.table)
        (List.finRange r.q) fun a _ => same _ (before r a i)
    rw [verify_position,verify_position]
    simp only [run,hp]

theorem reply_tape : Paper.Lem.replyTape := by
  intro A W o r prior x hx w
  unfold possible contexts at hx
  erw [mem_support_bind_iff] at hx
  obtain ⟨z,hz,hx⟩ := hx
  erw [mem_support_bind_iff] at hx
  obtain ⟨n,_,hx⟩ := hx
  erw [mem_support_bind_iff] at hx
  obtain ⟨t,_,hx⟩ := hx
  have he := eq_of_mem_support_pure _ hx
  subst x
  have hv := whole r (z,n,t) w (prior z hz)
  refine ⟨hv.1,verify_position r _ _,?_,?_⟩
  · intro a j new first
    exact (hv.2 a new).2 j first.1 first.2
  · intro j v h
    exact stable r _ v w j (fun k hk => (h k hk).symm)

end

end CredProofs.Theory.Oracle.Tape
