import CredProofs.Security.Concrete.RangeRetry

/-! App. E.C. The three-run replay allowance gives count one or four. An occupied prior blocks a complete return. With three fresh tags the public bit tests three independent first alternatives against the retained words. A timeout omits both markers. -/
namespace CredProofs.Security.Concrete.RangeMarkers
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
abbrev Marker := Nat × Bool
abbrev Marked (G N D : Type) (d : Nat) := Report G N D d × Option Bool × Marker
abbrev Pool := Fin (2^192 * 2^192 - 1)

def changed (w : Word) : Law Bool :=
  letI : NeZero (2^192 * 2^192 - 1) := ⟨by decide⟩
  (fun j : Pool => decide ((decode (Fin.succAbove (n:=2^192 * 2^192 - 1) w j) : Fr) ≠ decode w))
    <$> draw Pool

def tally (old : Fin 3 → Option Word) (w : Words) : Law Marker := do
  let z ← Kept.words
  let cost := if ∀ i, (old i).getD (z i) = z i then 4 else 1
  if ∀ i, old i = none then
    let x ← changed (w 0)
    let y ← changed (w 1)
    let b ← changed (w 2)
    return (cost,x && y && b)
  else return (cost,false)

def display (judge : Packet G N D d → Words → Bool) (x : Report G N D d) :
    Law (Marked G N D d) :=
  match x.2.1 with
  | none => pure (x,none,0,false)
  | some (p,w) => (fun b => (x,some (judge p w),b)) <$> tally (t ∘ address s p) w

open scoped Classical in
def decision (p : Packet G N D d) (w : Words) := decide (checks s k.val n p w)

def live : Law (Marked G N D d) :=
  program s k m v sig n t >>= display s t (decision s k n)

def annotate (x : Report G N D d) := display s t (fun _ _ => true) x

theorem reconstructed [DecidableEq G] (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig)) :
    live s k m v sig n t = (program s k m v sig n t >>= annotate s t) := by
  apply OracleComp.bind_congr_of_forall_mem_support
  intro x hx
  rw [program,mem_support_bind_iff] at hx
  obtain ⟨r,_,h⟩ := hx
  have candidate := (on_tape s k m v sig n t r good ok hs x h).2.1
  unfold annotate display
  cases hopt : x.2.1 with
  | none => rfl
  | some a =>
    have active : gate s m v r := by
      by_contra ng
      have deny : ¬enabled (front ((makeR) r 0)) := ng
      simp only [RangeRun.read,ite_eq_right deny,mem_support_pure_iff] at h
      rw [h] at hopt
      exact Option.some_ne_none a hopt.symm
    obtain ⟨p,w,eq,_,yes,_⟩ := candidate.mpr active
    rw [eq] at hopt
    rw [← Option.some.inj hopt]
    classical
    simp only [decision,decide_eq_true yes]

theorem same [DecidableEq G] (m' : Values) (v' : Frˣ) (sig' : G × Fr)
    (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig))
    (ok' : allowed s m') (hs' : possible (issue s k.val (v'.val • s.H,m')) (some sig'))
    (disc : disclose m = disclose m') :
    live s k m v sig n t =ᵈ live s k m' v' sig' n t :=
  (RangeTables.choice s k m v sig n t good ok hs m' v' sig' ok' hs' disc).bind_left _

def fresh (issuer : G) (disc : Pair) (n : N) :=
  RangeTables.simulate s issuer disc n >>= annotate s (fun _ => none)

theorem exact_empty [DecidableEq G] (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig)) :
    live s k m v sig n (fun _ => none) =ᵈ fresh s (pk) (disclose m) n := by
  rw [reconstructed s k m v sig n _ good ok hs]
  exact (RangeTables.empty s k m v sig n good ok hs).bind_left _

def limited (issuer : G) (disc : Pair) (n : N) (b : Finset Word) (i : Nat) :
    Law (Option (Marked G N D d)) := do
  match ← RangeRetry.retry (RangeTicket.attempt s t b issuer disc n) i with
  | none => pure none
  | some x => some <$> annotate s t x

theorem exposure [DecidableEq G] (b : Finset Word) (i : Nat) (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig))
    (cov : RangeTicket.covered t b) :
    limited s t (pk) (disclose m) n b i =ᵈ (do
      let stop ← RangeRetry.expire b i
      if stop then pure none else some <$> live s k m v sig n t) := by
  have law := RangeRetry.law b _ _ (RangeTicket.once s k m v sig n t b good ok hs cov) i
  rw [reconstructed s k m v sig n t good ok hs]
  refine (law.bind_left _).trans ?_
  rw [bind_assoc]
  apply EvalDistEq.bind_right
  intro z
  cases z <;> simp only [ite_true,ite_false,Bool.false_eq_true,pure_bind,bind_map_left,map_bind] <;>
    exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.RangeMarkers
