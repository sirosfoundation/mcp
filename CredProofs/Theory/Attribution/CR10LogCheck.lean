import CredProofs.Model.Logged
import CredProofs.Model.LoggedExample
import CredProofs.Theory.Composition.Issuance
import CredProofs.Theory.Reuse.Coins

/-! §IV.C. The three claims concern the same early-issuance experiment.
The example fixes one wallet and quantifies over all its readers. -/
namespace CredProofs.LogReview
open OracleComp ENNReal Primitives Model Model.Installation Model.Examples
open Theory.Composition.Issuance

section Unique
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
  {T : Type} {cap : Nat} (w : g.Wallet T cap) (e : g.Extract T)

/-- A sufficient condition. This uses pointwise value binding, a stronger
    assumption than a bound on the advantage of admitted comparison clients. -/
theorem unique_of_full_coverage
    (bind : ∀ (u : c.Parameter) (x y : c.Message) (r t : c.Coin),
      c.commit u x r = c.commit u y t → x = y)
    (coverage : ∀ h t, g.accepted w h t →
      let q := (g.writer w h t).1.2
      ∀ i, (∃ v, (i,v) ∈ q.disclosed) ∨ ∃ j, q.positions j = i) :
    UniqueVector g w := by
  intro h t ok z x y hx hy
  funext i
  rcases coverage h t ok i with ⟨v,hv⟩ | ⟨j,rfl⟩
  · exact (hx.1.2.1 (i,v) hv).trans (hy.1.2.1 (i,v) hv).symm
  · exact bind h.1 _ _ (x.2 j) (y.2 j)
      ((congrFun hx.2 j).symm.trans (congrFun hy.2 j))

/-- Under full-vector uniqueness, support and opening recovery suffice. -/
theorem logged_bounds (pub : g.publicVectors) (unique : UniqueVector g w) :
    g.unsupported w ≤ g.miss w e ∧
    g.miss w e ≤ g.unsupported w +
      (s.openedTrial g.key).miss (g.marginal w) (g.writer w) e := by
  refine ⟨unsupported_le_miss g w e pub,?_⟩
  unfold Early.miss Early.unsupported Challenge.miss probability
  erw [← (retained_law g w e).prEvent_eq,prEvent_map,public_law,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono _ _ _ fun z miss => ?_
  by_cases op : succeeds
      (opens (g.key z.2.1.1) z.1.1 (g.writer w z.1 z.2.1).1 (g.writer w z.1 z.2.1).2.1)
      z.2.2.2
  · obtain ⟨x,out,valid⟩ := op
    refine Or.inl ⟨miss.1,?_⟩
    intro support
    obtain ⟨y,other,mem⟩ :=
      (explains_iff_exists_recovered g _ _ w z.1 z.2.1 z.2.2.1 pub).mp support
    have same := unique z.1 z.2.1 miss.1 x y valid other
    exact miss.2 ⟨x,out,valid,same.symm ▸ mem⟩
  · exact Or.inr ⟨miss.1.2,op⟩
end Unique

namespace Example

theorem binding : c.Binding (fun _ => True) 0 := by
  intro client _
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z _ ⟨x,_,hne,heq⟩
  exact hne heq

def evidence (b : Bool) : Evidence f auth :=
  (⟨row b,(),fun _ => ()⟩,fun _ => ())

theorem pub : g.publicVectors := ⟨fun _ _ _ => trivial,fun _ _ _ _ => eq_comm⟩

theorem accepts (h : s.Parameters) (n : Bool) : g.accepted w h (tape n) := by
  refine ⟨rfl,⟨trivial,?_,trivial⟩,⟨(),rfl,rfl⟩,fun _ => ⟨(),rfl,rfl⟩⟩
  refine ⟨List.nodup_nil,fun i j _ => Subsingleton.elim i j,?_,?_⟩
  · intro j hd
    cases hd
  · exact fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩

theorem valid (h : s.Parameters) (t : g.Tape Unit) (b : Bool) :
    (s.openedTrial g.key).valid h (g.writer w h t) (evidence b) := by
  refine ⟨⟨rfl,?_,fun _ => rfl⟩,rfl⟩
  intro d hd
  cases hd

theorem projected_law :
    g.earlyRun w = (do let b ← fair
                       return (tape (← fair),[row b])) := by
  simp only [Early.earlyRun,w,interact,Early.step,g,auth,bind_map_left,bind_assoc,pure_bind]
  congr 1
  funext b
  cases b <;> rfl

theorem supported : g.unsupported w = 0 := by
  unfold Early.unsupported probability
  rw [projected_law]
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z hz ⟨_,bad⟩
  simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,_,⟨b,_,n,_,rfl⟩,rfl⟩ := hz
  exact bad ((explains_iff_exists_recovered g _ _ w h (tape n) [row b] pub).mpr
    ⟨evidence b,valid h (tape n) b,List.mem_singleton_self _⟩)

def reader : g.Extract Unit := fun _ _ => pure (some (evidence false))

theorem opened : (s.openedTrial g.key).miss (g.marginal w) (g.writer w) reader = 0 := by
  unfold Challenge.miss probability
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z hz ⟨_,bad⟩
  simp only [Challenge.run,reader,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,t,_,_,rfl,rfl⟩ := hz
  exact bad ⟨_,rfl,valid h t false⟩

abbrev Visible := s.Parameters × Bool × Option (Evidence f auth)
def observation (e : g.Extract Unit) : Law Visible := do
  let h ← s.setup
  let n ← fair
  return (h,n,← e h (tape n))

def restore (b : Bool) (z : Visible) := (z.1,tape z.2.1,[row b],z.2.2)

theorem score_law (e : g.Extract Unit) :
    g.run w e =ᵈ (fair >>= fun b => restore b <$> observation e) := by
  unfold Early.run
  rw [projected_law]
  simp only [observation,restore,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  exact EvalDistEq.bind_bind_swap s.setup fair (fun h b => do
    let n ← fair
    return (h,tape n,[row b],← e h (tape n)))

def bad (b : Bool) (z : Visible) : Prop :=
  g.accepted w z.1 (tape z.2.1) ∧ ¬ succeeds
    (g.recovered w z.1 (tape z.2.1) [row b]) z.2.2

theorem one_fails (z : Visible) : bad false z ∨ bad true z := by
  have yes := accepts z.1 z.2.1
  by_cases holds : succeeds (g.recovered w z.1 (tape z.2.1) [row false]) z.2.2
  · right
    refine ⟨yes,?_⟩
    obtain ⟨x,out,_,mem⟩ := holds
    rintro ⟨y,out',_,mem'⟩
    obtain rfl := Option.some.inj (out.symm.trans out')
    have eq := (List.mem_singleton.mp mem).symm.trans (List.mem_singleton.mp mem')
    exact Bool.noConfusion (show false = true from congrFun eq 1)
  · exact Or.inl ⟨yes,holds⟩

theorem every_reader (e : g.Extract Unit) : 1 / 2 ≤ g.miss w e := by
  unfold Early.miss
  unfold probability
  erw [(score_law e).prEvent_eq]
  have avg := Theory.Reuse.Coins.average (fun b => restore b <$> observation e)
    (fun z => g.accepted w z.1 z.2.1 ∧ ¬ succeeds
      (g.recovered w z.1 z.2.1 z.2.2.1) z.2.2.2)
  unfold probability at avg
  erw [avg,prEvent_map,prEvent_map]
  apply ENNReal.div_le_div_right
  have certain : probability (observation e) (fun z => bad false z ∨ bad true z) = 1 :=
    (prEvent_eq_one_iff _ _).mpr fun z _ => one_fails z
  exact certain.symm.le.trans (prEvent_or_le (observation e) (bad false) (bad true))

/-- One and the same wallet exhibits all three error levels. -/
theorem separation :
    g.publicVectors ∧ c.Binding (fun _ => True) 0 ∧
    (∀ h n, g.accepted w h (tape n)) ∧ g.unsupported w = 0 ∧
    (∃ r, (s.openedTrial g.key).miss (g.marginal w) (g.writer w) r = 0) ∧
    (∀ r, 1 / 2 ≤ g.miss w r) :=
  ⟨pub,binding,accepts,supported,⟨reader,opened⟩,every_reader⟩

end Example
end CredProofs.LogReview
