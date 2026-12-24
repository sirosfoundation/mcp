import CredProofs.Security.Concrete.SharpGame
import CredProofs.Security.Concrete.FixedPhase

/-! §VII.C. The real signer, four-read check, public report, five tests and replay are all attached to the same controller. -/
namespace CredProofs.Security.Concrete.SharpBridge
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers
open Concrete.SharpLinear
open Concrete.SharpCore
open Model Concrete.SharpAudit
open Concrete.SharpSlots Concrete.HolderService
variable [DecidableEq G] [Fintype N] [Nonempty N] {S T : Type}
open Concrete.SharpGame
variable (p : Profile) (b : Counts) (c : Controller s S T b.post)
  (sim : Public G N D)

omit [Fintype N] [Nonempty N] in
theorem signed (k : Frˣ) (q : Row G) (a : G × Fr)
    (admitted : allowed s.B s.Y s.z s.scope s.base q = true)
    (issued : possible (if allowed s.B s.Y s.z s.scope s.base q then
      Keyed.issue (draw Fr) s.B s.Y k.val q.1 q.2 else pure none) (some a)) :
    (protocol s).issued (k.val • s.U) q := by
  rw [ite_eq_left admitted] at issued
  obtain ⟨den,good⟩ := Security.Honest.KeyedRate.issued _ _ _ _ _ _ _ issued
  refine ⟨k,rfl,a,?_,den,good⟩
  have nz := ((allowed_iff _ _ _ _ _ q).mp admitted).2.1
  intro zero
  rw [zero,smul_zero] at good
  exact nz good.symm

theorem policy (profile : p = .keyed ∨ p = .multiple)
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H) :
    (installation s p b c sim).policy p b := by
  refine ⟨⟨profile,Function.bijective_id,atoms Fr,diff,hu,hh,hb,Function.injective_id⟩,
    SharpGame.prior s p b c sim,?_,?_,?_⟩
  · intro k q stop
    unfold Installation.issue
    rw [stop]
    rfl
  · intro _
    refine ⟨Equiv.refl (Fin 4),?_⟩
    intro k z w
    exact ⟨fun _ => rfl,decision s k z w⟩
  · intro k _ q ok a issued
    exact signed s k q a ok issued

theorem supply (profile : p = .keyed ∨ p = .multiple) :
    (installation s p b c sim).supply p scalarOrder := by
  intro same
  rcases profile with rfl|rfl <;> cases same

theorem layout (profile : p = .keyed ∨ p = .multiple) :
    @Installation.wiring _ _ _ (built s b c (earlier s p b c sim)) inferInstance
      (inferInstanceAs (Fintype N)) (installation s p b c sim) p b WideWords.ell := by
  intro pre
  have eq : p.anticipated = 1 := by rcases profile with rfl|rfl <;> rfl
  rw [eq]
  exact TagLayout.keyed s (Collected.complete c.client (address s)) (earlier s p b c sim)
    (p.cells b) pre

theorem survives :
    (installation s p b c sim).survives p b (SharpGame.read s b c (earlier s p b c sim))
      ReplayOrder.shuffle := by
  refine ⟨fun _ _ _ ⟨_,_,bad⟩ => bad,?_⟩
  intro k _ z _ h t ht report
  have actualPhase := FixedPhase.retained (built s b c (earlier s p b c sim)) h ReplayOrder.shuffle t ht
  obtain ⟨e,emitted,x,hu,pub,win⟩ := report
  rw [actualPhase] at pub win
  have eq : (k : Frˣ).val = x := scalar s hu pub
  subst x
  refine ⟨output t.1.2.1 e,?_,(actual s k _ _ e).mpr win⟩
  exact congrArg (Option.map (output t.1.2.1)) emitted

end

end CredProofs.Security.Concrete.SharpBridge
