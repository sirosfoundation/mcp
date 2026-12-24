import CredProofs.Applied.DirectPs

/-! App. E.B. An empty table gives equal laws. -/
namespace CredProofs.Applied.PsExamples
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

theorem exact_at (ok : eligible s pm g x) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v) :
    PsWallet.actual s pm g n (fun _ => none) x =ᵈ
      PsFront.simulated s pm g n (fun _ => none) := by
  let empty : Board G H T N D := fun _ => none
  refine (PsJoint.left s pm g n empty x ok).symm.trans (EvalDistEq.trans ?_
    (PsFront.right s pm g n empty x ok cyc))
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  apply EvalDistEq.bind_congr_of_support
  intro z hz
  have he : z.1 = z.2.1 := by
    by_contra diff
    obtain ⟨_,_,was,_⟩ := PsCharge.contact s pm g n empty x ok z hz diff
    cases was
  rw [he]

theorem same (m u : Vector6) (p : Law PSKeys) (q : Law N)
    (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m)
    (ok' : Owners.usable s.scope s.base s.z u)
    (d : m 0 = u 0) (nym : hide pm (Pseudonym.nym s.z s.scope m) =
      hide pm (Pseudonym.nym s.z s.scope u)) :
    observe s pm (fun _ => none) m p q =ᵈ observe s pm (fun _ => none) u p q := by
  apply EvalDistEq.bind_right
  intro a
  have pub : disclosed s pm m a = disclosed s pm u a := by
    unfold disclosed publish
    rw [d,nym]
  have ok₂ := admissible s pm u a gen ok'
  rw [← pub] at ok₂
  unfold showOne
  rw [← pub]
  exact ((exact_at s pm _ _ _ (admissible s pm m a gen ok) cyc).trans
    (exact_at s pm _ _ _ ok₂ cyc).symm).map _

end

end CredProofs.Applied.PsExamples
