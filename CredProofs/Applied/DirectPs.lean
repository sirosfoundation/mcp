import CredProofs.Security.Concrete.PsFront
import CredProofs.Security.Concrete.PsOne
import CredProofs.Applied.Held

/-! App. E.B. Direct simulation from the published key and outputs for DATE or the overlapping pair, averaged with a cover chosen before the draw. -/
namespace CredProofs.Applied.DirectPs
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete
open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.PsPort Concrete.PsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)
open Concrete.TransferTable
open Concrete.PsBoard
variable (g : PsBoard.Public G H) (n : N) (t : Board G H T N D) (x : Witness G)
local notation "reg" => PsPort.inputs s
local notation "orc" => oracle (Key H) N D G (First T G)

open Lemmas.Probability.Distance Concrete.PsOne

theorem fixed (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (ok : eligible s pm g x) (ht : Oracle.consistent t) :
    distance (PsWallet.actual s pm g n t x) (PsFront.simulated s pm g n t) ≤
      ((PsCharge.prior s pm g n t).card : Cost) / scalarOrder := by
  let tape := PsJoint.joint s pm g n t x
  have bound := Applied.Held.direct (pure () : Law Unit) (fun _ => tape)
    (fun _ z => z.1 ≠ z.2.1) (fun _ z => pure z.1) (fun _ z => pure z.2.1)
    (fun _ r => pure r) _ scalarOrder (by decide)
    (fun _ _ z _ same => by dsimp only; rw [not_not.mp same]; exact EvalDistEq.rfl)
    (fun _ _ => PsRisk.gaps s pm g n t x ok hh ht)
  simp only [pure_bind,bind_pure] at bound
  rw [← distance_congr (PsJoint.left s pm g n t x ok) (PsFront.right s pm g n t x ok cyc)]
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact bound

def simulator (pk : Law (PsBoard.Public G H)) (q : Law N) := do
  let u ← pk
  let j ← q
  (fun r => (u,j,r)) <$> PsFront.simulated s pm u j t

def simulate (p : Law PSKeys) (q : Law N) (m : Vector6) :=
  simulator s pm t ((fun k => publish s pm (key s k) m) <$> p) q

theorem averaged (m : Vector6) (p : Law PSKeys) (q : Law N) (count : Nat)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m)
    (ht : Oracle.consistent t) (cap : limit s pm t m p q count) :
    distance (observe s pm t m p q) (simulate s pm t p q m) ≤ (count : Cost)/scalarOrder := by
  let F (a : Draw N) := (fun r => (disclosed s pm m a,a.2.2,r)) <$>
    PsFront.simulated s pm (disclosed s pm m a) a.2.2 t
  have eq : (PsOne.sample p q >>= F) =ᵈ simulate s pm t p q m := by
    simp only [PsOne.sample,F,simulate,simulator,disclosed,bind_map_left,bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro k
    exact EvalDistEq.bind_const _ _
  rw [← distance_congr EvalDistEq.rfl eq]
  apply distance_bind_le_on_support
  intro a ha
  exact (distance_map _ _ _).trans ((fixed s pm _ _ t _ hh cyc
    (admissible s pm m a gen ok) ht).trans (envelope s pm t m p q count cap a ha))
end

end CredProofs.Applied.DirectPs
