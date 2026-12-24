import CredProofs.Security.Concrete.PsSession

/-! App. E.B. A single charge on occupied cells for the direct simulation coupling and for the marked two-record game. -/
namespace CredProofs.Security.Concrete.PsRisk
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

open Concrete.PsWallet Concrete.PsJoint Concrete.PsCharge Lemmas.Probability.Bind
theorem feeAt (ok : eligible s pm g x) (hh : s.h ≠ 0) (ht : Oracle.consistent t) :
    probability (draw PsReply.Coins) (fun v => PsContact.contact s pm g n t x v) ≤
      ((prior s pm g n t).card : Cost) / scalarOrder := by
  let xs := (prior s pm g n t).toList
  let test := fun a v => a ∈ requests s pm g n x v
  have bound := over_list (draw PsReply.Coins) xs test (scalarOrder : Cost)⁻¹
    (fun a _ => once s pm g n x ok hh a)
  rw [div_eq_mul_inv,← Finset.length_toList]
  refine le_trans ?_ bound
  apply prob_mono
  intro v _ hit
  obtain ⟨a,ha,old⟩ := List.any_eq_true.mp hit
  have chosen := PsCharge.cover s pm g n t ht a old (fixes s pm g n x ok v a ha).1
  exact ⟨a,Finset.mem_toList.mpr chosen,ha⟩

theorem gaps (ok : eligible s pm g x) (hh : s.h ≠ 0) (ht : Oracle.consistent t) :
    probability (joint s pm g n t x) (fun y => y.1 ≠ y.2.1) ≤
      ((prior s pm g n t).card : Cost) / scalarOrder := by
  let E := fun v => PsContact.contact s pm g n t x v = true
  apply le_trans _ (feeAt s pm g n t x ok hh ht)
  let send := fun v w => (view s pm g n (PsWallet.observed s pm g n t x v w),
    redact s pm g n t (predicted s pm g n t x v w),requests s pm g n x v)
  have he := prob_bind_le_bad_add (draw PsReply.Coins)
    (fun v => do let w ← words; pure (send v w)) E (fun y => y.1 ≠ y.2.1) 0
  rw [add_zero] at he
  apply he
  intro v _ miss
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)
  intro z hz h
  simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨w,_,rfl⟩ := hz
  exact miss (PsContact.excluded s pm g n t x v w ok (fun e => h (congrArg (view s pm g n) e)))

theorem markedFee (ok : eligible s pm g x) (hh : s.h ≠ 0) (ht : Oracle.consistent t) :
    probability (wallet s pm g n t x) (fun y => marked s pm t y = none) ≤
      ((prior s pm g n t).card : Cost) / scalarOrder := by
  apply le_trans _ (feeAt s pm g n t x ok hh ht)
  have he := prob_bind_le_bad_add (draw PsReply.Coins) (PsWallet.run s pm g n t x)
    (fun v => PsContact.contact s pm g n t x v = true) (fun y => marked s pm t y = none) 0
  rw [add_zero] at he
  apply he
  intro v _ miss
  rw [(PsWallet.raw s pm g n t x v ok).prEvent_eq]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)
  intro z hz h
  simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨w,_,rfl⟩ := hz
  change ¬(requests s pm g n x v).any (fun a => (t a).isSome) = true at miss
  unfold PsWallet.observed PsWallet.attempt at h
  split at h
  · simp only [marked,deliver,mark,matching s pm g n x _ _ ok,ite_eq_right miss] at h
    exact Option.some_ne_none _ h
  · simp only [marked,mark] at h
    exact Option.some_ne_none _ h
end

end CredProofs.Security.Concrete.PsRisk
