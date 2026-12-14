-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledReplay

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L k : Nat} {State T : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : DigestWords → Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : T → AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : DigestWords → State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : ∀ t, (template t).nonce.size = 32)

local notation "Prefix(" u ")" => setup base bp2 key pol sign (pre u)
local notation "At(" t "," x ")" => atSetup base (template t) cred x
local notation "Req(" t "," x ")" => requestAt (template t) cred x
local notation "Key(" t "," x ")" => installed base bp2 key (template t) cred x
local notation "RunWallet(" u "," t "," x ")" => wallet u (Record.state x) Req(t,x)
local notation "Client(" u "," t "," x ")" => client (profile := profile) (At(t,x)) date pm pairing bp2
  (pure ()) (fun _ => Key(t,x)) (fun _ => view (Record.domain x)) (ConfiguredBbsSigningKey.publicKey (Key(t,x)))
  key.point nondegenerate (joinedShake G u) Req(t,x) RunWallet(u,t,x)
local notation "Verified(" t ")" => (fun x : Record L State => Result (At(t,x)) date pm)
local notation "Transcript(" t ")" => Saved Verified(t)
local notation "Accept(" t "," z ")" => score (profile := profile) (At(t,Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" t "," z ")" => scalarMessage (At(t,Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" t "," z ")" => deviceFrame (At(t,Sigma.fst z)) date pm Req(t,Sigma.fst z) (width t) (Prod.snd (Sigma.snd z))
local notation "Post(" u ")" => (fun (t : T) (x : Record L State) => Client(u,t,x))
local notation "Joined(" t "," u ")" => both Prefix(u) (Post(u) t)
local notation "Messages" => (fun (t : T) (z : Transcript(t)) => Payload(t,z))
local notation "Frames(" t ")" => (fun z : Transcript(t) => Frame(t,z))
local notation "Scores" => (fun (t : T) (z : Transcript(t)) => Accept(t,z))
local notation "Devices" => (fun (t : T) (u : DigestWords) => selected Joined(t,u) Frames(t))
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits


local notation "All" => (fun (t : T) (u : DigestWords) => Joined(t,u))
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (pol.encode (M (base.layout.layout.limbsSignedIndex j)))))
variable {r m : ℕ} (C : Cover r) (number : Coordinate r ≃ Fin m)
variable (F : Finset ByteArray)
local notation "ReturnedAt(" t "," e ")" => JointReturned base date pm pairing bp2 profile key pol sign
  (pre (Prod.snd e)) nondegenerate (joinedShake G (Prod.snd e)) (template t) cred (wallet (Prod.snd e))
  view fits (width t) C number (FieldCells.extend F (Prod.fst e))
local notation "Hit(" u ")" => interferes Prefix(u) Post(u) Messages (fun t => Devices t u) Scores

local notation "Clean(" t "," e "," z ")" => NoPrior (PublicFour.sha C number (FieldCells.extend F (Prod.fst e)) (Prod.fst (Prod.fst z)))
  (Messages t) (Devices t (Prod.snd e)) (Prod.fst (Prod.snd (Prod.fst z)))

/-- Preserve the no-prefix-hit fact already established by the joint
pricing argument. Prior hits are charged exactly once, in priorCharge. -/
theorem joint_fresh (sel : ∀ t u o, Selection C o (Devices t u))
    (checkedMap : base.disclosures = pol.readDisclosed)
    (seedChecks : ∀ M, pol.admits M → ∀ i,
      pol.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, pol.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (bits : base.transfer.bc ≤ 256)
    (size : limbs * base.transfer.reps ≤ 65536)
    (entropy : 128 ≤ base.transfer.bc * base.transfer.reps)
    (h s b q : ℕ)
    (early : ∀ u a d, IsQueryBoundP (pre u a d) (fun t => t.isLeft = true) h)
    (issues : ∀ u a d, IsQueryBoundP (pre u a d) (fun t => t.isRight = true) s)
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b)
    (late : ∀ u state req, IsQueryBoundP (wallet u state req) (fun _ => True) q)
    (draw : ProbComp T) (ν : ℝ≥0∞) (point : ∀ t, Pr{let x ← draw}[x = t] ≤ ν)
    (inj : Function.Injective (fun t => (template t).nonce))
    (covered : ∀ t, Occupancy.recoveryKeys C number (Messages t) (Devices t) (All t) Config ⊆ F)
    (addressed : ∀ u t, priorKeys Prefix(u) Post(u) Messages (fun a => Devices a u) t ⊆ F)
    (scalarCut aliasCut : ℕ) :
    let p := 4 + h + s*b
    let l := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
    Pr{let z ← schedule C number F Messages Devices All sel Scores draw}[Scores z.1 z.2.2.1.2.1 = true ∧ ¬ (ReturnedAt(z.1,z.2.1) z.2.2 ∧ Clean(z.1,z.2.1,z.2.2))] ≤
      Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν := by
  intro p l
  have work (t : T) (u : DigestWords) : IsQueryBoundP (All t u) (fun _ => True) (p+l) :=
    joined_budget base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) (template t) cred (wallet u) view h s b q (early u) (issues u) cost (late u)
  have role (t : T) (u : DigestWords) (z : Transcript(t)) : Alias.Registered (Devices t u z).tail :=
    joined_registered base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) (template t) cred (wallet u) view (width t) z
  refine schedule_priced C number F Messages Devices All sel Scores Config bits size entropy covered
    role (p+l) work draw (fun t u => Hit(u) t) (4 * priorCharge p l ν) ?_
    (fun t e z => ReturnedAt(t,e) z ∧ Clean(t,e,z)) ?_ scalarCut aliasCut
  · intro u
    exact joined_first_hits base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) template cred (wallet u) view fits width C number F h s b q
      (early u) (issues u) cost (late u) draw ν point inj (addressed u)
  · intro t e z ok safe partners
    let H := PublicFour.sha C number (FieldCells.extend F e.1) z.1.1
    have equality : z.1.2.1 = run (All t e.2) H := partners.1
    have fresh : NoPrior H (Messages t) (Devices t e.2) z.1.2.1 := by
      by_contra hit
      apply safe
      change Scores t (run (All t e.2) H) = true ∧ ¬ NoPrior H (Messages t) (Devices t e.2) (run (All t e.2) H)
      rw [← equality]
      exact ⟨ok,hit⟩
    refine ⟨?_,fresh⟩
    exact joined_returned base date pm pairing bp2 profile key pol sign (pre e.2) nondegenerate
      (joinedShake G e.2) (template t) cred (wallet e.2) view fits (width t) C number (FieldCells.extend F e.1)
      checkedMap seedChecks deviceChecks z ok fresh partners


end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
