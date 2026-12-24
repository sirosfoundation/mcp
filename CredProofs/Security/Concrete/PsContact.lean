import CredProofs.Security.Concrete.PsWallet

/-! App. E.B. On a hit the actual replies may differ, but the same address remains visible to the marking operation. A genuine refusal survives both marks. -/
namespace CredProofs.Security.Concrete.PsContact
open OracleComp ENNReal Schemes Primitives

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

open Concrete.PsWallet
variable (v : PsReply.Coins) (w : Words)
def contact := (requests s pm g n x v).any (fun a => (t a).isSome)

theorem clean {A : Type} (t : Table A Word) (a : Fin 3 → A)
    (safe : ¬((cells pm a 0).map Prod.fst).any (fun i => (t i).isSome) = true) :
    t (a 0) = none ∧ t (a 1) = none ∧ (pm = true → t (a 2) = none) := by
  cases pm <;> simp [cells] at safe ⊢ <;> exact safe

theorem clear (no : ¬contact s pm g n t x v = true) :
    observed s pm g n t x v w = predicted s pm g n t x v w := by
  obtain ⟨a,b,c⟩ := clean pm t (ask s g n x v) no
  unfold PsWallet.observed predicted PsWallet.attempt
  split
  · apply congrArg (deliver (reg) pm t)
    cases pm
    · simp only [Lookup.lookup,Lookup.coin,a,b,Option.getD_none]
      rfl
    · have eq : Lookup.lookup true t (ask s g n x v) w = w := by
        simp only [Lookup.lookup,Lookup.coin,a,b,c rfl,Option.getD_none,ite_true]
        funext i; fin_cases i <;> rfl
      rw [eq]
  · rfl

theorem erase (ok : eligible s pm g x) :
    marked s pm t (observed s pm g n t x v w) =
    marked s pm t (predicted s pm g n t x v w) := by
  by_cases hit : contact s pm g n t x v = true
  · change (requests s pm g n x v).any (fun a => (t a).isSome) = true at hit
    unfold PsWallet.observed predicted PsWallet.attempt
    split
    · simp only [marked,deliver,mark,matching s pm g n x _ _ ok,hit,ite_true]
    · rfl
  · rw [clear s pm g n t x v w hit]

theorem excluded (ok : eligible s pm g x)
    (diff : observed s pm g n t x v w ≠ TransferTable.restore t
      (marked s pm t (predicted s pm g n t x v w))) :
    contact s pm g n t x v = true := by
  by_contra miss
  rw [clear s pm g n t x v w miss] at diff
  apply diff
  unfold predicted PsWallet.attempt
  split
  · change ¬(requests s pm g n x v).any (fun a => (t a).isSome) = true at miss
    simp only [marked,deliver,mark,matching s pm g n x _ _ ok,ite_eq_right miss,
      TransferTable.restore,Option.getD_some]
  · rfl
end

end CredProofs.Security.Concrete.PsContact
