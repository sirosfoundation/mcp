-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9PriorRoles
import G9NonceFrames

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8200

variable {limbs n L k : Nat} {State T : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : T → AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : ∀ t, (template t).nonce.size = 32)

local notation "Prefix" => setup base bp2 key pol sign pre
local notation "At(" t "," x ")" => atSetup base (template t) cred x
local notation "Req(" t "," x ")" => requestAt (template t) cred x
local notation "Key(" t "," x ")" => installed base bp2 key (template t) cred x
local notation "RunWallet(" t "," x ")" => wallet (Record.state x) Req(t,x)
local notation "Client(" t "," x ")" => client (profile := profile) (At(t,x)) date pm pairing bp2
  (pure ()) (fun _ => Key(t,x)) (fun _ => view (Record.domain x)) (ConfiguredBbsSigningKey.publicKey (Key(t,x)))
  key.point nondegenerate G Req(t,x) RunWallet(t,x)
local notation "Verified(" t ")" => (fun x : Record L State => Result (At(t,x)) date pm)
local notation "Transcript(" t ")" => Saved Verified(t)
local notation "Accept(" t "," z ")" => score (profile := profile) (At(t,Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" t "," z ")" => scalarMessage (At(t,Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" t "," z ")" => deviceFrame (At(t,Sigma.fst z)) date pm Req(t,Sigma.fst z) (width t) (Prod.snd (Sigma.snd z))
local notation "Post" => (fun (t : T) (x : Record L State) => Client(t,x))
local notation "Joined(" t ")" => both Prefix (Post t)
local notation "Messages" => (fun (t : T) (z : Transcript(t)) => Payload(t,z))
local notation "Frames(" t ")" => (fun z : Transcript(t) => Frame(t,z))
local notation "Scores" => (fun (t : T) (z : Transcript(t)) => Accept(t,z))
local notation "Devices" => (fun t : T => selected Joined(t) Frames(t))
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits

/-- Every prior read is charged, including the four mandatory reads,
even when framing would already rule out some of these coincidences. -/
theorem joined_first_hits {r m : ℕ} (C : Cover r) (number : Coordinate r ≃ Fin m)
    (F : Finset ByteArray)
    (h s b q : ℕ)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) h)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s)
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True) q)
    (draw : ProbComp T) (ν : ℝ≥0∞) (point : ∀ t, Pr{let x ← draw}[x = t] ≤ ν)
    (inj : Function.Injective (fun t => (template t).nonce))
    (covers : ∀ t, priorKeys Prefix Post Messages Devices t ⊆ F) :
    Pr{let z ← (do let t ← draw
                   let w ← $ᵗ (TableTape F m)
                   pure (t,w))}[interferes Prefix Post Messages Devices Scores z.1
                     (PublicFour.sha C number (FieldCells.extend F z.2.1) z.2.2)] ≤
        4 * priorCharge (4+h+s*b) (q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)) ν := by
  refine four_first_hits C number F Prefix Post Messages Devices Scores
    (fun addr t => FitsNonce L date pm addr (template t).nonce)
    (fun addr t u ht hu => inj (fitsNonce_unique date pm addr _ _ ht hu)) ?_
    _ _ (setup_budget _ _ _ _ _ _ h s b early issues cost) ?_ covers draw ν point
  · intro t H z scored
    have rr : Devices t z = Frames(t) z := selected_run Joined(t) Frames(t) H
    obtain ⟨hs,hd⟩ := joined_nonce_frames base date pm pairing bp2 profile key pol sign pre nondegenerate
      G (template t) cred wallet view fits (width t) H z rfl scored
    constructor
    · intro i
      cases i using Fin.lastCases with
      | cast j =>
        simp only [sourceAt,Fin.snoc_castSucc]
        exact hs j
      | last =>
        simp only [sourceAt,Fin.snoc_last]
        exact (congrArg (fun x : DeviceFrame => FitsNonce L date pm x.key.1 (template t).nonce) rr).mpr hd
    · apply (congrArg (fun x : DeviceFrame => Alias.Registered x.tail) rr).mpr
      exact deviceFrame_registered (At(t,z.1)) date pm Req(t,z.1) (width t) z.2.2
  · intro t x
    exact client_cost (profile := profile) (At(t,x)) date pm pairing bp2 (pure ())
      (fun _ => Key(t,x)) (fun _ => view x.domain) (ConfiguredBbsSigningKey.publicKey (Key(t,x))) key.point nondegenerate G
      Req(t,x) RunWallet(t,x) q (late _ _)

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
