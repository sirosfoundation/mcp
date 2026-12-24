import CredProofs.Security.Concrete.PsBoard

/-! App. E.B. Reorder the independent PS challenge and credential coins around the retained predicate law. Both retained words use the original opening vector. -/
namespace CredProofs.Security.Concrete.FrontSplit
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.NativePair Concrete.Kept Concrete.Triad Schemes.Honest
noncomputable section
variable {Y Z : Type}
abbrev FrontTape := Opening × Tape

def early (v : PsReply.Coins) : FrontTape := (v.1,v.2.2)
def late (v : PsReply.Coins) := v.2.1
def pack (v : FrontTape) (u : PsReply.Core) : PsReply.Coins := (v.1,u,v.2)

theorem coins : draw PsReply.Coins =ᵈ (do
    let v ← draw FrontTape; let u ← draw PsReply.Core; pure (pack v u)) := by
  let : SampleableType FrontTape := SampleableType.ofFintype _
  let : SampleableType PsReply.Core := SampleableType.ofFintype _
  let : SampleableType PsReply.Coins := SampleableType.ofFintype _
  have ok : Function.Bijective (Function.uncurry pack) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun x => (early x,late x),fun _ => rfl,fun _ => rfl⟩
  exact (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f:=pack) ok).symm

theorem swap (k : Word → Word → Word → FrontTape → Law Y) :
    (do let a ← word; let b ← word; let c ← word; let v ← draw FrontTape; k a b c v) =ᵈ
    (do let b ← word; let c ← word; let v ← draw FrontTape; let a ← word; k a b c v) := by
  refine (EvalDistEq.bind_bind_swap _ _
    (fun a b => (do let c ← word; let v ← draw FrontTape; k a b c v))).trans ?_
  apply EvalDistEq.bind_right
  intro b
  refine (EvalDistEq.bind_bind_swap _ _
    (fun a c => (do let v ← draw FrontTape; k a b c v))).trans ?_
  apply EvalDistEq.bind_right
  intro c
  exact EvalDistEq.bind_bind_swap _ _ (fun a v => k a b c v)

theorem separate (actual : PsReply.Coins → Words → Y) (f : Opening → Tape → Words → Z)
    (rebuild : Z → Word → PsReply.Core → Y)
    (ignore : ∀ (v : FrontTape) b c a d, f v.1 v.2 ![a,b,c] = f v.1 v.2 ![d,b,c])
    (step : ∀ (v : FrontTape) (w : Words),
      (fun u => actual (pack v u) w) <$> draw PsReply.Core =ᵈ
        rebuild (f v.1 v.2 w) (w 0) <$> draw PsReply.Core) :
    (do let v ← draw PsReply.Coins; let w ← words; pure (actual v w)) =ᵈ (do
      let z ← frontLaw f; let a ← word; let u ← draw PsReply.Core; pure (rebuild z a u)) := by
  let k := fun (a b c : Word) (v : FrontTape) =>
    (do let u ← draw PsReply.Core; pure (rebuild (f v.1 v.2 ![0,b,c]) a u) : Law Y)
  refine (EvalDistEq.bind_bind_swap _ _ (fun v w => (pure (actual v w) : Law Y))).trans ?_
  have eq : (do let w ← words; let v ← draw PsReply.Coins; pure (actual v w)) =ᵈ
      (do let a ← word; let b ← word; let c ← word; let v ← draw FrontTape; k a b c v) := by
    simp only [words,bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro a
    apply EvalDistEq.bind_right
    intro b
    apply EvalDistEq.bind_right
    intro c
    refine (coins.bind_left _).trans ?_
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro v
    have e := step v ![a,b,c]
    rw [ignore v b c a 0,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at e
    exact e
  refine eq.trans ((swap k).trans ?_)
  refine (EvalDistEq.bind_const word _).symm.trans ?_
  simp only [frontLaw,words,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro d
  apply EvalDistEq.bind_right
  intro b
  apply EvalDistEq.bind_right
  intro c
  apply EvalDistEq.bind_right
  intro v
  rw [ignore v b c d 0]
end

end CredProofs.Security.Concrete.FrontSplit
