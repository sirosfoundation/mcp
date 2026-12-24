import CredProofs.Security.Concrete.VisibleReplay

/-! App. D.E. The reporter receives the published issuer, retained client state and lazy table. The challenger alone evaluates the original decision. -/
namespace CredProofs.Security.Concrete.Delivery
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Concrete.VisibleReplay
open scoped Classical
noncomputable section
variable {A W : Type} {o : Oracle A W} {r : Replay A W o}
  (x : Installation r) (sh : W → Law (List W))

def emptyCase : Prop :=
  ∀ k n y, x.report k n y (fun _ => (none,0)) = none

abbrev Message := r.Nonce × r.Run × Option x.Out

def send (k : r.Issuer) (s : r.State) (t : Table A W) : Law (Message x) := do
  let z ← (visible r k s t).trials sh
  return (z.1.1.2.1,z.1.2,x.report k z.1.1.2.1 z.1.2 z.2)

def test (k : r.Issuer) (a : Message x) : Prop :=
  r.structureOK k a.1 a.2.1.1 ∧ ∀ i, r.binds a.1 a.2.1.1 i ∧
    succeeds (r.verify k a.2.1.1 i) (a.2.1.2.2 (r.address a.2.1.1 i))

def scored (k : r.Issuer) (a : Message x) : Option x.Out :=
  if test x k a then a.2.2 else none

theorem constant {X Z : Type} (p : Law X) (f : X → Law Z) (z : Z)
    (right : ∀ a ∈ support p, f a = pure z) : (p >>= f) =ᵈ (pure z : Law Z) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const p (pure z))
  apply EvalDistEq.bind_congr_of_support
  intro a ha
  rw [right a ha]

variable (h : Phase A W r.Issuer r.State r.Row)
local notation "pub" => visible r h.issuer h.state h.table

theorem law {Z : Type} (pay : Option x.Out → Z) (blank : emptyCase x) :
    (do let z ← ({r with first := pure h} : Replay A W o).trials sh
        pure (pay (x.report h.issuer z.1.1.2.1 z.1.2 z.2))) =ᵈ
      (do let a ← send x sh h.issuer h.state h.table
          pure (pay (scored x h.issuer a))) := by
  simp only [send,trials,contexts,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun n => ?_
  refine EvalDistEq.bind_right _ fun d => ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  let ctx : r.Context := (h,n,d)
  let y := r.run ctx w
  have guard (a : Option x.Out) : test x h.issuer (n,y,a) ↔ r.accepts ctx y := Iff.rfl
  by_cases ok : r.accepts ctx y
  · have eq : ({r with first := pure h} : Replay A W o).find sh ctx w =
        (pub).find sh (⟨h.issuer,h.state,h.table,[]⟩,n,d) w :=
      funext fun i => on_accept ({r with first := pure h} : Replay A W o) sh h n d w ok i
    erw [eq]
    refine EvalDistEq.bind_right _ fun a => ?_
    have yes := (guard (x.report h.issuer n y a)).mpr ok
    change pure (pay (x.report h.issuer n y a)) =ᵈ
      pure (pay (scored x h.issuer (n,y,x.report h.issuer n y a)))
    rw [scored,ite_eq_left yes]
  · refine EvalDistEq.trans (my := (pure (pay none) : Law Z)) ?_ ?_
    · apply constant
      intro a ha
      have miss := on_reject ({r with first := pure h} : Replay A W o) sh h n d w ok a ha
      rw [funext miss]
      erw [blank h.issuer n y]
    · symm
      apply constant
      intro a _
      have no := mt (guard (x.report h.issuer n y a)).mp ok
      change pure (pay (scored x h.issuer (n,y,x.report h.issuer n y a))) = pure (pay none)
      rw [scored,ite_eq_right no]
end

end CredProofs.Security.Concrete.Delivery
