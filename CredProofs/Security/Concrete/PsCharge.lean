import CredProofs.Security.Concrete.PsJoint

/-! §VII.A. The occupied set precedes the fresh draw and ranges over every digest. A contact fixes the blinding at coordinate one in either layout. -/
namespace CredProofs.Security.Concrete.PsCharge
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

open Concrete.PsWallet Concrete.PsJoint Lemmas.Probability.Bind
def chosenSet := {a | (t a).isSome ∧ ∃ d, relevant s pm g n d a}
open scoped Classical in
def prior := if h : (chosenSet s pm g n t).Finite then h.toFinset else ∅

theorem cover (ht : Oracle.consistent t) :
    Held.cover t (fun a => ∃ d, relevant s pm g n d a) (prior s pm g n t) := by
  have fin : (chosenSet s pm g n t).Finite := Set.Finite.subset ht (fun _ h => h.1)
  unfold prior
  simp only [fin,↓reduceDIte]
  exact fun _ h hr => fin.mem_toFinset.mpr ⟨h,hr⟩

theorem fixes (ok : eligible s pm g x) (v : PsReply.Coins) (a : FamilyKey G H T N D)
    (mem : a ∈ requests s pm g n x v) :
    (∃ d, relevant s pm g n d a) ∧ PublicPrior.pin a = x.1 1 • s.g + v.1 0 • s.h := by
  rw [← matching s pm g n x v 0 ok] at mem
  obtain ⟨k,rfl,_,_,_⟩ := ok
  let p := trial s pm (publish s pm (key s k) x.1) n x v 0
  refine ⟨⟨p.1.header.digest,p,rfl,rfl,rfl,rfl,mem⟩,?_⟩
  obtain ⟨i,rfl,_⟩ := included (reg) pm p mem
  exact PublicPrior.pinned (reg) p.1 i

theorem once (ok : eligible s pm g x) (hh : s.h ≠ 0) (a : FamilyKey G H T N D) :
    probability (draw PsReply.Coins) (fun v => a ∈ requests s pm g n x v) ≤
      (scalarOrder : Cost)⁻¹ := by
  by_cases seen : ∃ v, a ∈ requests s pm g n x v
  · obtain ⟨v,hv⟩ := seen
    have eq := (CoinProjection.uniform_coin (R:=Core × Tape)).prEvent_eq
      (· = CoinProjection.coin v)
    rw [prEvent_map] at eq
    refine (prob_mono _ (F:=fun b => CoinProjection.coin b = CoinProjection.coin v) ?_).trans_eq ?_
    · intro u _ hu
      apply smul_left_injective Fr hh
      exact add_left_cancel ((fixes s pm g n x ok u a hu).2.symm.trans
        (fixes s pm g n x ok v a hv).2)
    · exact (eq.trans (atoms Fr _)).trans (congrArg (fun a : Nat => (a : Cost)⁻¹) order)
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun v _ hv => seen ⟨v,hv⟩)).le.trans zero_le

theorem charge (ok : eligible s pm g x) (hh : s.h ≠ 0) (a : FamilyKey G H T N D) :
    probability (joint s pm g n t x) (fun y => a ∈ y.2.2) ≤ (scalarOrder : Cost)⁻¹ := by
  refine le_trans (le_of_eq ?_) (once s pm g n x ok hh a)
  apply decide_at
  intro v _ z hz
  simp only [possible,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨w,_,rfl⟩ := hz
  rfl

theorem contact (ok : eligible s pm g x)
    (y : PacketView G H T N D × PacketView G H T N D × List (FamilyKey G H T N D))
    (seen : possible (joint s pm g n t x) y) (diff : y.1 ≠ y.2.1) :
    ∃ a ∈ y.2.2, (t a).isSome ∧ ∃ d, relevant s pm g n d a := by
  simp only [possible,joint,mem_support_bind_iff,mem_support_pure_iff] at seen
  obtain ⟨v,_,w,_,rfl⟩ := seen
  have hit := PsContact.excluded s pm g n t x v w ok (fun e => diff (congrArg (view s pm g n) e))
  obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp hit
  exact ⟨a,ha,ht,(fixes s pm g n x ok v _ ha).1⟩
end

end CredProofs.Security.Concrete.PsCharge
