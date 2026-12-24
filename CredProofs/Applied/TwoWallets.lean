import CredProofs.Applied.PsExamples
import CredProofs.Security.Concrete.DifferentDates
import CredProofs.Security.Concrete.MatchedSource
import CredProofs.Security.Concrete.PsOne
import CredProofs.Applied.Held

/-! App. E.B. Compare the marked real wallets through the shared BBS source. The hit and missing-output charges each occur once. -/
namespace CredProofs.Applied.TwoWallets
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

theorem fixed (y : Witness G)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (ok : eligible s pm g x) (ok' : eligible s pm g y) (ht : Oracle.consistent t) :
    distance (PsWallet.actual s pm g n t x) (PsWallet.actual s pm g n t y) ≤
      heldFee scalarOrder (PsCharge.prior s pm g n t).card := by
  classical
  obtain ⟨src,good,fee,retained⟩ := MatchedSource.shared s pm g n x y hh cyc ok ok'
  refine (distance_bind_le_of_common_kernel _ _ _).trans ?_
  refine Applied.Held.twoReal src (frontLaw (PsRebuild.kept s pm y)) t (keys (reg) pm)
    _ _ (PsJoint.censored s pm g n t) _ _ (by decide)
    good fee ?_ (PsJoint.marks s pm g n t y cyc ok') (PsRisk.markedFee s pm g n t x ok hh ht)
  rw [retained]
  exact PsJoint.marks s pm g n t x cyc ok

theorem averaged (m u : Vector6) (p : Law PSKeys) (q : Law N) (count : Nat)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m)
    (ok' : Owners.usable s.scope s.base s.z u)
    (d : m 0 = u 0) (same : hide pm (Pseudonym.nym s.z s.scope m) =
      hide pm (Pseudonym.nym s.z s.scope u))
    (ht : Oracle.consistent t) (cap : limit s pm t m p q count) :
    distance (observe s pm t m p q) (observe s pm t u p q) ≤ heldFee scalarOrder count := by
  apply distance_bind_le_on_support
  intro a ha
  have pub : disclosed s pm m a = disclosed s pm u a := by
    unfold disclosed publish
    rw [d,same]
  have ok₂ := admissible s pm u a gen ok'
  rw [← pub] at ok₂
  unfold showOne
  rw [← pub]
  exact (distance_map _ _ _).trans ((fixed s pm _ _ t _ _ hh cyc
    (admissible s pm m a gen ok) ok₂ ht).trans
      (add_le_add_left (envelope s pm t m p q count cap a ha) _))

open PsExamples (same)

theorem example_pair (p : Law PSKeys) (q : Law N) (count : Nat)
    (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ns : s.scope ≠ 0) (nb : s.base ≠ 0)
    (ht : Oracle.consistent t) (cap : ∀ m, limit s true t m p q count) :
    ∃ m u : Vector6, m 0 = u 0 ∧ m 1 ≠ u 1 ∧
      Pseudonym.nym s.z s.scope m = Pseudonym.nym s.z s.scope u ∧
      Owners.usable s.scope s.base s.z m ∧ Owners.usable s.scope s.base s.z u ∧
      distance (observe s true t m p q) (observe s true t u p q) ≤ heldFee scalarOrder count ∧
      (observe s true (fun _ => none) m p q =ᵈ observe s true (fun _ => none) u p q) := by
  obtain ⟨m,u,d,diff,nym,h1,h2⟩ := DifferentDates.distinct s.toSetup ns nb
  exact ⟨m,u,d,diff,nym,h1,h2,TwoWallets.averaged s true t m u p q count hh cyc gen
    h1 h2 d nym ht (cap m),same s true m u p q cyc gen h1 h2 d nym⟩
end

end CredProofs.Applied.TwoWallets
