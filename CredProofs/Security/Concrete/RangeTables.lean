import CredProofs.Security.Concrete.RangePublic

/-! App. E.C. The wallet reads all three actual prior cells, including hits. Fresh simulation uses the public point and disclosures. No secret enters the builder. -/
namespace CredProofs.Security.Concrete.RangeTables
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet
variable (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
  (t : Prior G N D d)
local notation "pk" => k.val • s.U
local notation "makeR" => play s (pk) m v sig n
local notation "eqA" => Classical.typeDecidableEq (Query G N D d)
open Concrete.RangeRun

def route (w : Words) (p : Packet G N D d) := Lookup.lookup true t (address s p) w

open scoped Classical in
def record (p : Packet G N D d) (w : Words) : Report G N D d :=
  if enabled (front p) then (front p,some (p,w),Lookup.store eqA true t (address s p) w)
  else (front p,none,t)

theorem injective (p : Packet G N D d) : Function.Injective (address s p) := by
  apply Function.LeftInverse.injective (g := RangePort.index)
  intro i
  fin_cases i <;> rfl

def resolved (r : Tape d) (w : Words) := (makeR) r (route s t w ((makeR) r 0))
def output (w : Words) (p : Packet G N D d) := record s t p (route s t w p)

theorem lookup (r : Tape d) (w : Words) (val : Valid s) (ok : allowed s m) :
    route s t w (resolved s k m v sig n t r w) = route s t w ((makeR) r 0) := by
  unfold route resolved
  rw [aligned s k m v sig n r _ 0 val ok]

theorem actual (r : Tape d) (val : Valid s) (ok : allowed s m) :
    read s k m v sig n t r =ᵈ (do
      let w ← Kept.words
      return output s t w (resolved s k m v sig n t r w)) := by
  let p := (makeR) r 0
  by_cases h : enabled (front p)
  · rw [RangeRun.read,ite_eq_left h]
    refine ((Lookup.supplied eqA true t _ (injective s p)).bind_left _).trans ?_
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro w
    have active : enabled (front (resolved s k m v sig n t r w)) := h
    rw [output,lookup s k m v sig n t r w val ok,record,ite_eq_left active]
    unfold resolved
    rw [aligned s k m v sig n r (route s t w p) 0 val ok]
    rfl
  · rw [RangeRun.read,ite_eq_right h]
    refine EvalDistEq.trans (EvalDistEq.bind_const Kept.words _).symm ?_
    apply EvalDistEq.bind_right
    intro w
    have deny : ¬enabled (front (resolved s k m v sig n t r w)) := h
    rw [output,record,ite_eq_right deny]
    exact EvalDistEq.rfl

theorem rolled (val : Valid s) (ok : allowed s m) :
    program s k m v sig n t =ᵈ (do
      let w ← Kept.words
      let r ← draw (Tape d)
      pure (output s t w (resolved s k m v sig n t r w))) := by
  refine (EvalDistEq.bind_right _ (fun r => actual s k m v sig n t r val ok)).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ (fun r w => pure (output s t w
    (resolved s k m v sig n t r w)))

variable [DecidableEq G] (good : Good s) (ok : allowed s m)
  (hs : possible (issue s k.val (v.val • s.H,m)) (some sig))
include good ok hs in
theorem choice (m' : Values) (v' : Frˣ) (sig' : G × Fr) (ok' : allowed s m')
    (hs' : possible (issue s k.val (v'.val • s.H,m')) (some sig'))
    (same : disclose m = disclose m') :
    program s k m v sig n t =ᵈ program s k m' v' sig' n t := by
  refine (rolled s k m v sig n t good.range ok).trans (EvalDistEq.trans ?_
    (rolled s k m' v' sig' n t good.range ok').symm)
  apply EvalDistEq.bind_right
  intro w
  have h := ChosenAnswers.selected (draw (Tape d)) (draw (Tape d))
    (makeR) (play s (pk) m' v' sig' n) (route s t w) 0
    (fun r i j => congrArg (fun a => Lookup.lookup true t a w) (aligned s k m v sig n r i j good.range ok))
    (fun r i j => congrArg (fun a => Lookup.lookup true t a w) (aligned s k m' v' sig' n r i j good.range ok'))
    (fun a => by
      have ha := RangePublic.fixed s k m v sig n a good ok hs
      rw [same] at ha
      exact ha.trans (RangePublic.fixed s k m' v' sig' n a good ok' hs').symm)
  have he := h.map (output s t w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at he
  exact he

def simulate (issuer : G) (disc : Pair) (n : N) : Law (Report G N D d) := do
  let w ← Kept.words
  let r ← draw (Tape d)
  return record s (fun _ => none) (RangePublic.build s issuer disc n w r) w

include good ok hs in
theorem empty :
    program s k m v sig n (fun _ => none) =ᵈ simulate s (pk) (disclose m) n := by
  refine (rolled s k m v sig n _ good.range ok).trans ?_
  apply EvalDistEq.bind_right
  intro w
  have eq := (RangePublic.fixed s k m v sig n w good ok hs).map (fun p => record s (fun _ => none) p w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at eq
  refine EvalDistEq.trans ?_ eq
  apply EvalDistEq.bind_right
  intro r
  have clear (p : Packet G N D d) : route s (fun _ => none) w p = w := by
    funext i; fin_cases i <;> rfl
  rw [output,clear,resolved,clear]
  exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.RangeTables
