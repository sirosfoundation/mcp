-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9DeviceAliasWire

/-! The two colliding replies are the actual inner digest observations
of the original scored client and the retained sibling. -/
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open OracleComp OracleSpec SharedShaReplay Socket Star CanonicalFourSlot SharedShaXmd
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour
open SharedShaReplay.AuxiliaryTransfer
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)
variable (request : AnnexPresentationRequest) (P : OracleComp RawSHA Presentation)
variable (width : request.nonce.size = 32)

local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request P
local notation "Score" => score (profile := profile) base date pm pairing bp2 fits
local notation "Frames" => deviceFrame base date pm request width
local notation "Messages" => scalarMessage base date pm pairing bp2
local notation "Selector" => selected ClientRun Frames
local notation "Seen" => Result base date pm

/-- Exact selected message bytes and observed inner SHA reply on a
successful run of the raw presentation client. -/
theorem scored_inner (H : PublicSHA) (a : Seen)
    (reached : a = run ClientRun H) (scored : Score a = true) :
    a.map (fun v => v.2.inner) = some (H (Frames a).key.1) := by
  subst a
  rw [client_exact] at scored ⊢
  cases emitted : run P H with
  | none => rw [emitted] at scored; cases scored
  | some pair =>
    obtain ⟨env,input⟩ := pair
    rw [emitted] at scored
    simp only [Option.bind] at scored ⊢
    cases parsed : readRegisteredWireOutput base date pm (parseAt base H env) request env input with
    | none => rw [parsed] at scored; cases scored
    | some o =>
      obtain ⟨hr,he,_⟩ := readRegisteredWireOutput_inputs base date pm (parseAt base H env) parsed
      have addr := deviceAddress (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
        nondegenerate shake request width H env o he hr
      have keyEq := Sum.inr.inj addr
      exact congrArg (fun x : LogicalDeviceKey => some (H x.1)) keyEq

/-- The scored physical client witnesses both sides of the collision
at their actual unsigned message addresses. The two outside replies
are also the observed inner digests, including in the substituted run. -/
theorem wire_deviceAlias_collision {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (sel : Selection C outside Selector) {z : Response n Seen}
    (seen : z ∈ support (PublicFour.joint C number outside Messages Selector sel ClientRun Score))
    (aliased : DeviceAlias C number outside Selector z) :
    ∃ rs, z.1.2.2 = some rs ∧
      let a := z.1.2.1
      let b := (rs (Fin.last 3)).2
      let x := Frames a
      let y := Frames b
      Score a = true ∧ Score b = true ∧ x.tail = y.tail ∧
      x.key.1 ≠ y.key.1 ∧ outside x.key.1 = outside y.key.1 ∧
      a.map (fun v => v.2.inner) = some (outside x.key.1) ∧
      b.map (fun v => v.2.inner) = some (outside y.key.1) := by
  obtain ⟨rs,retained,orig,other,ok,passed,diff,same,replies,tails⟩ :=
    supported_deviceAlias_collision base date pm request width C number outside ClientRun
      Messages sel Score seen aliased
  let H := PublicFour.sha C number outside z.1.1
  let x := Frames z.1.2.1
  have read : H x.key.1 = outside x.key.1 :=
    at_message C number outside z.1.1 _ (registeredMessage_long _ _ _ x.nonceLen)
      (deviceMessageAddress_ne_binding _ _ _)
  have inner := scored_inner (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate shake fits request P width _ _ orig ok
  have next := scored_inner (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
    nondegenerate shake fits request P width _ _ other passed
  exact ⟨rs,retained,ok,passed,tails,diff,same,inner.trans (congrArg some read),
    next.trans (congrArg some (replies.symm.trans (read.trans same)))⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
