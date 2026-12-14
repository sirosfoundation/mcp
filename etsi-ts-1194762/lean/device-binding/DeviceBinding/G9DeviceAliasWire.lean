-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9DeviceAlias
import DeviceBinding.G9PhysicalSelection

/-! Discharge the device alias framing premise for the physical
registered-wire selector. Its failed parses also have a defined frame.
No score, matching or acceptance hypothesis is needed. -/
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open OracleComp OracleSpec SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour
open SharedShaReplay.AuxiliaryTransfer
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (request : AnnexPresentationRequest) (width : request.nonce.size = 32)

private theorem byte_width {n : Nat} (f : Fin n → Fin 256) :
    (⟨Array.ofFn (fun i => UInt8.ofFin (f i))⟩ : ByteArray).size = n := by
  simp [ByteArray.size]

/-- These widths follow from the exact representation of the accepted
tail, with no bound on the number of transfers. -/
theorem bindingTail_registered {reps : Nat} (t : BindingTail limbs reps) :
    PublicFour.Alias.Registered (BindingTail.toBytes limbs reps t) := by
  obtain ⟨nonce,tr,oc,link,sm⟩ := t
  exact Or.inr ⟨byte_width nonce,byte_width oc,byte_width link,byte_width sm⟩

private theorem chosen_tail {P : DeviceFrame → Prop} (existsFrame : ∃ f, P f)
    (registered : ∀ f, P f → PublicFour.Alias.Registered f.tail) :
    PublicFour.Alias.Registered existsFrame.choose.tail :=
  registered _ existsFrame.choose_spec

theorem deviceFrame_registered (z : Result base date pm) :
    PublicFour.Alias.Registered (deviceFrame base date pm request width z).tail := by
  cases z with
  | none => exact Or.inl rfl
  | some pair =>
    obtain ⟨T,obs⟩ := pair
    simp only [deviceFrame]
    split
    · refine chosen_tail _ ?_
      intro x hx
      let dev := runtimeDevicePort base (fun o : RegisteredWireOutput base date pm T => o.original)
      have same : (dev.first obs.output).val = x.tail := congrArg Prod.snd hx
      rw [← same]
      obtain ⟨t,bytes,_⟩ := wireTail_digest_preimage ((deviceCodec base).first_decodes (dev.first obs.output))
      rw [← bytes]
      exact bindingTail_registered t
    · exact Or.inl rfl

variable {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n) (outside : PublicSHA)
variable (Q : OracleComp RawSHA (Result base date pm))
local notation "Selector" => selected Q (deviceFrame base date pm request width)

/-- Applies in particular to the exact selector of wire_recovery, for
Q equal to the scored physical client. The reduction holds for every
response, even without restricting to the support of the joint search. -/
theorem selected_deviceAlias_iff (z : Response n (Result base date pm)) :
    DeviceAlias C number outside Selector z ↔ DeviceMessageCollision outside Selector z :=
  deviceAlias_iff C number outside Selector
    (fun a => deviceFrame_registered base date pm request width (representative Q a).val) z

theorem selected_deviceAlias_collision {z : Response n (Result base date pm)}
    (aliased : DeviceAlias C number outside Selector z) :
    ∃ rs, z.1.2.2 = some rs ∧
      (Selector z.1.2.1).key.1 ≠ (Selector (rs (Fin.last 3)).2).key.1 ∧
      outside (Selector z.1.2.1).key.1 = outside (Selector (rs (Fin.last 3)).2).key.1 :=
  ((selected_deviceAlias_iff base date pm request width C number outside Q z).mp aliased).collision

local notation "Frames" => deviceFrame base date pm request width

/-- On a retained search output, both messages are the actual parsed
frames of scored runs. The sibling uses the binding pivot of the first
run, and its own inner read is unchanged by that pivot. This also
covers outputs that fail the later compatibility test. -/
theorem supported_deviceAlias_collision
    (msg : Result base date pm → Fin 3 → ByteArray) (sel : Selection C outside Selector)
    (test : Result base date pm → Bool) {z : Response n (Result base date pm)}
    (seen : z ∈ support (PublicFour.joint C number outside msg Selector sel Q test))
    (aliased : DeviceAlias C number outside Selector z) :
    ∃ rs, z.1.2.2 = some rs ∧
      let H := PublicFour.sha C number outside z.1.1
      let x := Frames z.1.2.1
      let child := rs (Fin.last 3)
      let y := Frames child.2
      let next := substitute H x.key child.1
      z.1.2.1 = run Q H ∧ child.2 = run Q next ∧
      test z.1.2.1 = true ∧ test child.2 = true ∧
      x.key.1 ≠ y.key.1 ∧ outside x.key.1 = outside y.key.1 ∧
      H x.key.1 = next y.key.1 ∧ x.tail = y.tail := by
  obtain ⟨rs,retained,diff,same,tails⟩ :=
    (selected_deviceAlias_iff base date pm request width C number outside Q z).mp aliased
  -- A constant post-test only extracts the run/score invariants of
  -- an already retained tuple. It has no effect on the search law.
  obtain ⟨orig,ok,rs',retained',all⟩ := PublicRounds.search_sound
    (simulateQ (route C number outside) Q) test (pick C number outside msg Selector sel)
    (fun _ _ _ _ => true) seen ⟨rs,retained,by simp [Socket.FirstAccepting.keep,PublicRounds.atIndex]⟩
  have eq : rs' = rs := Option.some.inj (retained'.symm.trans retained)
  subst rs'
  obtain ⟨_,_,other,_,passed⟩ := all (Fin.last 3)
  rw [exactRun] at orig
  rw [exactRun,PublicFour.update,device_address C number outside msg Selector sel _ _] at other
  let H := PublicFour.sha C number outside z.1.1
  let x := Frames z.1.2.1
  let child := rs (Fin.last 3)
  let y := Frames child.2
  have selectedEq (a : Result base date pm) (T : PublicSHA) (h : a = run Q T) :
      Selector a = Frames a := by rw [h,selected_run]
  have first := selectedEq _ _ orig
  rw [first] at other
  have second := selectedEq _ _ other
  rw [first,second] at diff same tails
  refine ⟨rs,retained,orig,other,ok,passed,diff,same,?_,tails⟩
  have read (u : DeviceFrame) : H u.key.1 = outside u.key.1 :=
    at_message C number outside z.1.1 _ (registeredMessage_long _ _ _ u.nonceLen)
      (deviceMessageAddress_ne_binding _ _ _)
  have kept : substitute H x.key child.1 y.key.1 = H y.key.1 :=
    Function.update_of_ne (deviceMessageAddress_ne_binding _ _ _ _ _) _ _
  exact (read x).trans (same.trans ((read y).symm.trans kept.symm))

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
