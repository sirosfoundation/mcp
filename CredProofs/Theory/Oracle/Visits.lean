import CredProofs.Theory.Oracle.LiveCells

/-! §V.D. Substitute only displays, keeping the real signing schedule, actual reachability and all table updates. -/
namespace CredProofs.Theory.Oracle.Visits
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)

open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {n : Nat} (p : s.Strategy X n)
    (ε : s.Request → s.Nonce → Table A W → Cost)
open LiveCells

def hybrid : (n : Nat) → s.Journal → s.Strategy X n → Law (Option X × s.Journal)
  | 0,j,strategy => (fun x => (some x,j)) <$> strategy
  | k+1,j,strategy => do
    match ← strategy with
    | .inl x => return (some x,j)
    | .inr (a,cont) =>
      let (reply,y) ← mixed s b sim j a
      if y.stopped then return (none,y)
      else hybrid k y (cont reply)

theorem carry {Y Z : Type} (r t : Law Y) (f g : Y → Law Z) (pay : Z → Cost)
    (start fee : Cost) (price : distance r t ≤ fee)
    (step : ∀ a, possible r a → distance (f a) (g a) + (start + fee) ≤ mean (f a) pay) :
    distance (r >>= f) (t >>= g) + start ≤ mean (r >>= f) pay := by
  let k := fun a => distance (f a) (g a)
  have w := weighted r t f g k (fun _ _ => le_rfl)
  refine (add_le_add (w.trans (add_le_add price le_rfl)) (le_refl start)).trans ?_
  rw [under_bind]
  calc
    _ = mean r (fun a => k a + (start + fee)) := by
      rw [Lemmas.Probability.Expectation.add,constant]
      ac_rfl
    _ ≤ _ := monotone _ _ _ step

def ledger (z : Option X × s.Journal) : Cost := recorded s b p ε z.2

theorem visits (price : s.displayBound b p sim ε)
    (k : Nat) (j : s.Journal) (strategy : s.Strategy X k) (hj : good s b p j) :
    distance (s.execute b none k j strategy) (hybrid s b sim k j strategy) +
        recorded s b p ε j ≤ mean (s.execute b none k j strategy) (ledger s b p ε) := by
  induction k generalizing j with
  | zero =>
    rw [execute,hybrid,distance_self,zero_add]
    erw [under_map]
    exact (constant (show Law X from strategy) (recorded s b p ε j)).symm.le
  | succ k ih =>
    rw [execute,hybrid]
    refine carry _ _ _ _ _ _ 0 (distance_self _).le ?_
    intro z _
    rw [add_zero]
    rcases z with x|⟨a,cont⟩
    · simp [distance_self,on_pure,ledger]
    · obtain ⟨fee,hfee,ok⟩ := each s b sim p ε price hj a
      refine carry (s.step b none j a) (mixed s b sim j a) _ _ _ _ fee hfee ?_
      rintro ⟨answer,y⟩ hy
      obtain ⟨hg,he⟩ := ok _ hy
      rw [← he]
      cases hs : y.stopped
      · simp only [hs,Bool.false_eq_true,↓reduceIte]
        exact ih y (cont answer) hg
      · simp [hs,distance_self,on_pure,ledger]

theorem total (price : s.displayBound b p sim ε) :
    distance (s.execute b none n s.start p) (hybrid s b sim n s.start p) ≤
      s.charge b p ε := by
  have h := visits s b sim p ε price n s.start p (initial s b p)
  refine (le_add_right (le_refl _)).trans (h.trans (monotone _ _ _ ?_))
  intro z hz
  classical
  unfold ledger recorded
  apply le_of_eq
  congr 1
  apply List.map_congr_left
  intro v hv
  have : s.liveAt b p v.1 v.2.1 v.2.2 := ⟨z,hz,hv⟩
  simp [this]

theorem cover (price : s.displayBound b p sim ε) (grow : s.growth b p)
    (z : Option X × s.Journal) (hz : possible (s.execute b none n s.start p) z) :
    Replay.cover (b.reads + b.growth*b.displays) (fun a => (z.2.table a).isSome) := by
  have final : good s b p z.2 := by
    refine Journal.finish s b none (good s b p) ?_ n p s.start (initial s b p) rfl z hz
    intro j hj _ a z' h
    obtain ⟨_,_,ok⟩ := each s b sim p ε price hj a
    exact (ok z' h).1
  obtain ⟨cr,cd,heap⟩ := final.2
  obtain ⟨l,len,all⟩ := heap grow (fun v hv => ⟨z,hz,hv⟩)
  exact ⟨l,len.trans (Nat.add_le_add cr (Nat.mul_le_mul_left _ cd)),all⟩

end

end CredProofs.Theory.Oracle.Visits
