import CredProofs.Paper.Generic.SharedOracle
import CredProofs.Paper.Generic.AppendixC

/-! §V.D. Execute a bounded adaptive strategy, retaining the final journal even on a stop. -/
namespace CredProofs.Theory.Oracle.Journal
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)

theorem finish (mode : Option s.Simulation) (I : s.Journal → Prop)
    (stepInv : ∀ j, I j → j.stopped = false → ∀ a z, possible (s.step b mode j a) z → I z.2)
    (n : Nat) (p : s.Strategy X n) (j : s.Journal) (hj : I j) (run : j.stopped = false)
    (z : Option X × s.Journal) (hz : possible (s.execute b mode n j p) z) : I z.2 := by
  induction n generalizing j with
  | zero =>
    unfold possible at hz
    rw [execute] at hz
    erw [support_map, Set.mem_image] at hz
    obtain ⟨x,_,rfl⟩ := hz
    exact hj
  | succ n ih =>
    unfold possible at hz
    rw [execute,mem_support_bind_iff] at hz
    obtain ⟨a,_,hz⟩ := hz
    rcases a with x|⟨a,k⟩
    · have h := eq_of_mem_support_pure _ hz
      subst z
      exact hj
    · erw [mem_support_bind_iff] at hz
      obtain ⟨⟨reply,y⟩,hy,hz⟩ := hz
      have ht := stepInv j hj run a (reply,y) hy
      change z ∈ support (if y.stopped then pure (none,y) else _) at hz
      cases h : y.stopped
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hz
        exact ih (k reply) y ht h hz
      · simp only [h, ↓reduceIte] at hz
        have h' := eq_of_mem_support_pure _ hz
        subst z
        exact ht

def delayed : s.Slot → Prop
  | .live q _ x => s.admitted q = true ∧ x = none
  | _ => True

def within (j : s.Journal) : Prop :=
  j.direct ≤ b.direct ∧ j.corrupt ≤ b.corrupt ∧
  j.calls ≤ b.direct + b.corrupt ∧
  (j.stopped = false → j.calls ≤ j.direct + j.corrupt) ∧
  j.successes = j.entitled ∧ ∀ i, delayed s (j.cells i)

theorem updated {j : s.Journal} (hj : within s b j) (i : Fin s.slots) {v : s.Slot}
    (h : delayed s v) : ∀ r, delayed s (Function.update j.cells i v r) := by
  intro r
  by_cases e : r = i
  · simpa [e] using h
  · simpa [Function.update_of_ne e] using hj.2.2.2.2.2 r

theorem initial : within s b s.start := by
  simp [within,start,delayed]

theorem reservation {j : s.Journal} (hj : within s b j) (i : Fin s.slots) (m : s.Input)
    (z : s.Reply × s.Journal) (hz : possible (s.reserve (some sim) j i m) z) :
    within s b z.2 := by
  have changeSlot : ∀ v, delayed s v →
      within s b {j with cells := Function.update j.cells i v} :=
    fun v hv => ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,updated s b hj i hv⟩
  unfold possible reserve at hz
  split at hz
  · erw [mem_support_bind_iff] at hz
    obtain ⟨⟨q,x⟩,_,hz⟩ := hz
    cases ha : s.admitted q
    · simp [ha] at hz
      subst z
      exact changeSlot _ trivial
    · simp only [ha,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨w,_,hz⟩ := hz
      cases w <;> simp at hz <;> subst z
      · exact changeSlot _ trivial
      · exact changeSlot _ ⟨ha,rfl⟩
  · have e := eq_of_mem_support_pure _ hz
    subst z
    exact hj

theorem disclosure {j : s.Journal} (hj : within s b j) (run : j.stopped = false)
    (i : Fin s.slots) (z : s.Reply × s.Journal) (hz : possible (s.release b j i) z) :
    within s b z.2 := by
  have hc := hj.2.2.2.1 run
  have hd := hj.1
  unfold possible release at hz
  split at hz
  · have e := eq_of_mem_support_pure _ hz
    subst z
    exact hj
  · rename_i q x pending hcell
    have hp := hj.2.2.2.2.2 i
    rw [hcell,delayed] at hp
    obtain ⟨_,rfl⟩ := hp
    split at hz
    · have e := eq_of_mem_support_pure _ hz
      subst z
      exact hj
    · rename_i room
      simp only [sign,bind_assoc,pure_bind] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨_|a,_,hz⟩ := hz
      · have e := eq_of_mem_support_pure _ hz
        subst z
        refine ⟨hd,hj.2.1,?_,by simp,hj.2.2.2.2.1,hj.2.2.2.2.2⟩
        dsimp
        omega
      · have e := eq_of_mem_support_pure _ hz
        subst z
        refine ⟨hd,?_,?_,?_,?_,updated s b hj i (v := .disclosed x a) trivial⟩
        · exact Nat.lt_of_not_ge room
        · dsimp
          omega
        · intro _
          dsimp
          omega
        · simpa using congrArg (· ++ [q]) hj.2.2.2.2.1
  · have e := eq_of_mem_support_pure _ hz
    subst z
    exact hj

theorem direct {j : s.Journal} (hj : within s b j) (run : j.stopped = false)
    (q : s.Request) (z : s.Reply × s.Journal)
    (hz : possible (s.step b (some sim) j (.direct q)) z) : within s b z.2 := by
  have hc := hj.2.2.2.1 run
  have hd := hj.2.1
  simp only [possible,step] at hz
  split at hz
  · have e := eq_of_mem_support_pure _ hz
    subst z
    exact hj
  · rename_i room
    have h := Nat.lt_of_not_ge room
    split at hz
    · have e := eq_of_mem_support_pure _ hz
      subst z
      refine ⟨h,hd,hj.2.2.1,?_,hj.2.2.2.2.1,hj.2.2.2.2.2⟩
      intro _
      dsimp
      omega
    · simp only [sign,bind_assoc,pure_bind] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨a,_,hz⟩ := hz
      have e := eq_of_mem_support_pure _ hz
      subst z
      refine ⟨h,hd,?_,?_,?_,hj.2.2.2.2.2⟩
      · dsimp
        omega
      · intro _
        dsimp
        omega
      · simp [hj.2.2.2.2.1]

theorem paid {j : s.Journal} (hj : within s b j) (run : j.stopped = false)
    (action : s.Action) (z : s.Reply × s.Journal)
    (hz : possible (s.step b (some sim) j action) z) : within s b z.2 := by
  rcases action with q|⟨i,m⟩|⟨i,n⟩|a|i
  · exact direct s b sim hj run q z hz
  · exact reservation s b sim hj i m z hz
  · simp only [possible,step] at hz
    split at hz
    · have h := eq_of_mem_support_pure _ hz
      subst z
      exact hj
    · split at hz
      · erw [mem_support_bind_iff] at hz
        obtain ⟨⟨notice,t⟩,_,hz⟩ := hz
        have h := eq_of_mem_support_pure _ hz
        subst z
        exact hj
      · have h := eq_of_mem_support_pure _ hz
        subst z
        exact hj
  · simp only [possible,step] at hz
    split at hz
    · have h := eq_of_mem_support_pure _ hz
      subst z
      exact hj
    · erw [mem_support_bind_iff] at hz
      obtain ⟨⟨w,t⟩,_,hz⟩ := hz
      have h := eq_of_mem_support_pure _ hz
      subst z
      exact hj
  · exact disclosure s b hj run i z hz

theorem limits (n : Nat) (p : s.Strategy X n) (z : Option X × s.Journal)
    (hz : possible (s.execute b (some sim) n s.start p) z) :
    z.2.calls ≤ b.direct + b.corrupt ∧ z.2.successes = z.2.entitled := by
  have h := finish s b (some sim) (within s b) (fun _ => paid s b sim)
    n p s.start (initial s b) rfl z hz
  exact ⟨h.2.2.1,h.2.2.2.2.1⟩

theorem supplementary : Paper.Lem.supplementCap := by
  intro A W X o s b draw make n p _ z hz
  unfold possible supplementRun at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨m,hm,hz⟩ := hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨_|a,ha,hz⟩ := hz
  · have h := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨Nat.le_add_left _ _,rfl,rfl,m,hm,ha⟩
  · erw [mem_support_bind_iff] at hz
    obtain ⟨r,hr,hz⟩ := hz
    have h := eq_of_mem_support_pure _ hz
    subst z
    obtain ⟨bound,log⟩ := limits s b (make m a) n p r hr
    exact ⟨Nat.add_le_add_right bound 1,m,a,hm,ha,hr,rfl,congrArg (m :: ·) log⟩

end CredProofs.Theory.Oracle.Journal
