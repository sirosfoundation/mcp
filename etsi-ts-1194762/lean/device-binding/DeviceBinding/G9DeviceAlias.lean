-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourJoint
import DeviceBinding.SharedShaDirectReader

/-! A device alias can arise from two different unsigned message
addresses giving the same inner SHA digest. This reduction uses a
length argument for the five registered tail fields. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace Alias

/-- Four equal field widths suffice. The remaining transfer width
follows from equality of the total lengths of the binding addresses. -/
def SameWidths (x y : DeviceBindingTailBytes) : Prop :=
  x.noncePoint.size = y.noncePoint.size ∧ x.onCurve.size = y.onCurve.size ∧
  x.link.size = y.link.size ∧ x.scalarMultiplication.size = y.scalarMultiplication.size

private theorem length_eq {a b : BindingDigest} {x y : DeviceBindingTailBytes}
    (eq : bindingAddress a x = bindingAddress b y) :
    x.noncePoint.size + x.transfers.size + x.onCurve.size + x.link.size + x.scalarMultiplication.size =
    y.noncePoint.size + y.transfers.size + y.onCurve.size + y.link.size + y.scalarMultiplication.size := by
  have same := congrArg ByteArray.size eq
  simp only [bindingAddress, frame, List.foldl_cons, List.foldl_nil, appendField_size, be_size] at same
  omega

private def fields (a : BindingDigest) (x : DeviceBindingTailBytes) : List (String × ByteArray) :=
  [("message_digest", be 32 a.val), ("K", x.noncePoint),
    ("transfer_announcements", x.transfers), ("on_curve_first", x.onCurve),
    ("link_first", x.link), ("sm_first_messages", x.scalarMultiplication)]

/-- Use the fixed-width byte reader on equal frames. In particular,
this does not require the four-octet length encoder to be injective
on arbitrary natural numbers. -/
theorem binding_eq_of_widths {a b : BindingDigest} {x y : DeviceBindingTailBytes}
    (widths : SameWidths x y) (eq : bindingAddress a x = bindingAddress b y) :
    a = b ∧ x = y := by
  obtain ⟨hk,ho,hl,hs⟩ := widths
  have ht : x.transfers.size = y.transfers.size := by
    have := length_eq eq
    omega
  have left := readFrameWords_frame (deviceDST "hashed-binding-challenge") (fields a x)
  have right := readFrameWords_frame (deviceDST "hashed-binding-challenge") (fields b y)
  have shape : (fields a x).map (fun (n,v) => (n,v.size)) = (fields b y).map (fun (n,v) => (n,v.size)) := by
    simp only [fields,List.map_cons,List.map_nil,be_size,hk,ho,hl,hs,ht]
  change frame _ (fields a x) = frame _ (fields b y) at eq
  rw [shape,eq] at left
  have parts := left.symm.trans right
  simp only [fields,List.map_cons,List.map_nil,List.cons.injEq,and_true] at parts
  obtain ⟨digest,point,tr,oc,link,sm⟩ := parts
  constructor
  · simpa only [digestFromBE_be] using congrArg digestFromBE digest
  · cases x
    cases y
    simp_all only

/-- These are the four fixed width checks used from each
parsed tail. Failed parses are represented by five empty fields. -/
def Registered (x : DeviceBindingTailBytes) : Prop :=
  x = ⟨ByteArray.empty,ByteArray.empty,ByteArray.empty,ByteArray.empty,ByteArray.empty⟩ ∨
    (x.noncePoint.size = 33 ∧ x.onCurve.size = 297 ∧ x.link.size = 396 ∧
      x.scalarMultiplication.size = 462 * 128)

theorem binding_eq {a b : BindingDigest} {x y : DeviceBindingTailBytes}
    (hx : Registered x) (hy : Registered y) (eq : bindingAddress a x = bindingAddress b y) :
    a = b ∧ x = y := by
  apply binding_eq_of_widths _ eq
  have sizes := length_eq eq
  rcases hx with rfl | ⟨k,oc,link,sm⟩ <;> rcases hy with rfl | ⟨k',oc',link',sm'⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · change 0 + 0 + 0 + 0 + 0 = _ at sizes
    omega
  · change _ = 0 + 0 + 0 + 0 + 0 at sizes
    omega
  · exact ⟨k.trans k'.symm,oc.trans oc'.symm,link.trans link'.symm,sm.trans sm'.symm⟩

theorem preimage_eq {H : PublicSHA} {x y : DeviceFrame}
    (hx : Registered x.tail) (hy : Registered y.tail)
    (diff : x.key ≠ y.key) (eq : preimage H x.key = preimage H y.key) :
    x.key.1 ≠ y.key.1 ∧ H x.key.1 = H y.key.1 ∧ x.tail = y.tail := by
  obtain ⟨answers,tails⟩ := binding_eq hx hy eq
  exact ⟨fun same => diff (Prod.ext same tails),answers,tails⟩

end Alias

variable {b n : ℕ} {A : Type}

/-- Exact condition on the original and the retained device sibling.
Their unsigned message addresses differ and collide on the outside
SHA table. Their binding tails agree byte for byte. -/
def DeviceMessageCollision (outside : PublicSHA) (dev : A → DeviceFrame) (z : Response n A) : Prop :=
  ∃ rs, z.1.2.2 = some rs ∧
    let x := dev z.1.2.1
    let y := dev (rs (Fin.last 3)).2
    x.key.1 ≠ y.key.1 ∧ outside x.key.1 = outside y.key.1 ∧ x.tail = y.tail

theorem deviceAlias_iff (C : Cover b) (number : Coordinate b ≃ Fin n) (outside : PublicSHA)
    (dev : A → DeviceFrame) (registered : ∀ a, Alias.Registered (dev a).tail)
    (z : Response n A) :
    DeviceAlias C number outside dev z ↔ DeviceMessageCollision outside dev z := by
  constructor
  · rintro ⟨rs,retained,diff,eq⟩
    refine ⟨rs,retained,?_⟩
    rw [at_preimage,at_preimage] at eq
    exact Alias.preimage_eq (registered _) (registered _) diff eq
  · rintro ⟨rs,retained,diff,same,tails⟩
    refine ⟨rs,retained,fun equal => diff (congrArg Prod.fst equal),?_⟩
    rw [at_preimage,at_preimage]
    exact congrArg₂ bindingAddress same tails

/-- Drop the tail condition to obtain an ordinary two-address
collision at the particular retained message pair. -/
theorem DeviceMessageCollision.collision {outside : PublicSHA} {dev : A → DeviceFrame}
    {z : Response n A} (h : DeviceMessageCollision outside dev z) :
    ∃ rs, z.1.2.2 = some rs ∧
      (dev z.1.2.1).key.1 ≠ (dev (rs (Fin.last 3)).2).key.1 ∧
      outside (dev z.1.2.1).key.1 = outside (dev (rs (Fin.last 3)).2).key.1 := by
  obtain ⟨rs,retained,diff,same,_⟩ := h
  exact ⟨rs,retained,diff,same⟩

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
