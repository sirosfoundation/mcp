import CredProofs.Theory.Oracle.Charges
import CredProofs.Paper.Generic.SharedOracle

/-! §V.B. Retain the centre before charging nonce contact, and account for searches even when no witness is returned. -/
namespace CredProofs.Theory.Oracle.Original
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open Lemmas.Probability.Expectation Lemmas.Probability.Bind Lemmas.Probability.Events
variable (shuffle : W → Law (List W))

def earlier (c : Phase A W r.Issuer r.State r.Row) (n : r.Nonce) : Prop :=
  ∃ a, (c.table a).isSome ∧ ∃ p i, r.address p i = a ∧ r.binds n p i

def contact (z : r.Trial) : Prop := earlier r z.1.1.1 z.1.1.2.1
def absent (z : r.Trial) : Prop :=
  ∃ i, r.accepts z.1.1 z.1.2 ∧ z.1.1.1.table (r.address z.1.2.1 i) = none ∧
    ¬ succeeds (r.partner z.1.1 z.1.2 i) (z.2 i).1

theorem marginal : (Prod.fst <$> r.trials shuffle) =ᵈ r.original := by
  simp only [trials,original,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun x => ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  exact EvalDistEq.bind_const _ _

theorem unsupported (e : r.Reader) : r.unsupported ≤ r.miss e shuffle := by
  unfold Replay.unsupported probability
  rw [← (marginal r shuffle).prEvent_eq,prEvent_map]
  apply prob_mono
  rintro z _ ⟨acc,none⟩
  refine ⟨acc,?_⟩
  rintro ⟨a,_,ok⟩
  exact none ⟨a,ok⟩

theorem separate (e : r.Reader) (join : r.resolves e shuffle) :
    r.miss e shuffle ≤ probability (r.trials shuffle) (contact r) +
      probability (r.trials shuffle) (absent r) +
      probability (r.trials shuffle) e.issuerEvent + probability (r.trials shuffle) e.localEvent := by
  let fail := fun z : r.Trial => ((contact r z ∨ absent r z) ∨ e.issuerEvent z) ∨ e.localEvent z
  have incl : r.miss e shuffle ≤ probability (r.trials shuffle) fail := by
    refine prob_mono _ ?_
    rintro z hz ⟨pass,miss⟩
    by_cases old : contact r z
    · exact .inl (.inl (.inl old))
    by_cases lost : absent r z
    · exact .inl (.inl (.inr lost))
    have pairs : ∀ i, succeeds (r.partner z.1.1 z.1.2 i) (z.2 i).1 := by
      intro i
      by_contra err
      apply lost
      refine ⟨i,pass,?_,err⟩
      by_contra h
      exact old ⟨_,Option.isSome_iff_ne_none.mpr h,_,i,rfl,(pass.2 i).1⟩
    rcases join z hz pass pairs with h|h|h
    · exact False.elim (miss h)
    · exact .inl (.inr h)
    · exact .inr h
  exact incl.trans ((prEvent_or_le _ _ _).trans (add_le_add
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl)) le_rfl))

variable [Fintype W] [Fintype r.Nonce] (b : Budget)

theorem nonce (layout : r.layout b) :
    probability (r.trials shuffle) (contact r) ≤
      ((b.Q * b.anticipated : Nat) : Cost) / Fintype.card r.Nonce := by
  have m : (fun z : r.Trial => (z.1.1.1,z.1.1.2.1)) <$> r.trials shuffle =ᵈ
      (do let s ← r.first; return (s,← r.fresh)) := by
    have q := (marginal r shuffle).map (fun z => (z.1.1,z.1.2.1))
    simp only [Functor.map_map] at q
    refine q.trans ?_
    simp only [original,contexts,bind_assoc,pure_bind,map_bind,map_pure]
    refine EvalDistEq.bind_right _ fun t => ?_
    refine EvalDistEq.bind_right _ fun n => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (r.coins t.issuer t.state n) _)
    exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
  have proj := m.prEvent_eq (fun z => earlier r z.1 z.2)
  rw [prEvent_map] at proj
  unfold probability contact
  rw [proj,Nat.cast_mul,mul_div_assoc]
  apply prob_bind_le
  intro t ht
  obtain ⟨⟨addresses,size,cover⟩,_⟩ := layout.2.2.2.1 t ht
  let hit := fun a n => ∃ p i, r.address p i = a ∧ r.binds n p i
  have single (a : A) (_ : a ∈ addresses) :
      probability r.fresh (hit a) ≤ (b.anticipated : Cost) / Fintype.card r.Nonce := by
    obtain ⟨l,len,all⟩ := layout.2.2.2.2.1 a
    refine (prob_mono r.fresh (F := fun n => ∃ m ∈ l, n = m) (fun n _ h => ⟨n,all n h,rfl⟩)).trans ?_
    exact (over_list r.fresh l (fun m n => n = m) _ (fun m _ => (layout.2.2.1 m).le)).trans
      (mul_le_mul_left (Nat.cast_le.mpr len) _)
  have contactLe := over_list r.fresh addresses hit _ single
  simp only [probability,bind_pure_comp,prEvent_map]
  exact (prEvent_mono _ _ _ (fun n h => by
    obtain ⟨a,ha,hm⟩ := h
    exact ⟨a,cover a ha,hm⟩)).trans
      (contactLe.trans (mul_le_mul_left (Nat.cast_le.mpr size) _))

end

end CredProofs.Theory.Oracle.Original
