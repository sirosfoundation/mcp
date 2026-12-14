-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointPriced
import DeviceBinding.G9AttemptMarginal

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8200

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
local notation "Ret(" C "," number "," F "," t "," e ")" => JointReturned base date pm pairing bp2 profile key pol sign
  (pre (Prod.snd e)) nondegenerate (joinedShake G (Prod.snd e)) (template t) cred (wallet (Prod.snd e))
  view fits (width t) C number (FieldCells.extend F (Prod.fst e))

/-- For a finite nonce tape, one finite physical table supports the original
law, both profiles of the recovery bound and the cost of the same search.
The event retains the five explicit alternatives to a valid certificate.
Private tapes other than the nonce are fixed. -/
theorem joint_covered_recovery [Fintype T]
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
    (scalarCut aliasCut : ℕ) :
    let p := 4 + h + s*b
    let l := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
    ∃ (r : ℕ) (C : Cover r) (m : ℕ) (number : Coordinate r ≃ Fin m)
      (sel : ∀ t u o, Selection C o (Devices t u)) (F : Finset ByteArray),
      (∀ t, Occupancy.fullKeys C number (Messages t) (Devices t) (All t) Config ⊆ F) ∧
      (∀ u t, priorKeys Prefix(u) Post(u) Messages (fun a => Devices a u) t ⊆ F) ∧
      (∀ t, (fun a => (a.1.2, a.2.1.2.1)) <$>
        Occupancy.after (X := fun _ => Response m Transcript(t))
          (Occupancy.attempt C number (Messages t) (Devices t) (All t) (sel t) (Scores t) F) =ᵈ
        (do let u ← $ᵗ DigestWords
            let a ← runPublic (publicBbsReader (All t u)) (fun _ => none)
            pure (u,a.1))) ∧
      (∀ t (e : Occupancy.Environment F), expRuns
        (Occupancy.attempt C number (Messages t) (Devices t) (All t) (sel t) (Scores t) F e)
        ≤ 1 + ((p+l+4 : ℕ) : ℝ≥0∞)) ∧
      Pr{let z ← schedule C number F Messages Devices All sel Scores draw}[Scores z.1 z.2.2.1.2.1 = true ∧
        ¬ Ret(C,number,F,z.1,z.2.1) z.2.2] ≤
        Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν := by
  intro p l
  obtain ⟨r,C,m,num,sel,F,covered,addressed⟩ :=
    joined_footprint base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred wallet view fits width
  refine ⟨r,C,m,num,sel,F,covered,addressed,?_,?_,?_⟩
  · intro t
    exact Occupancy.attempt_marginal C num (Messages t) (Devices t) (All t) (sel t) (Scores t) F Config (covered t)
  · intro t e
    have work : IsQueryBoundP (All t e.2) (fun _ => True) (p+l) :=
      joined_budget base date pm pairing bp2 profile key pol sign (pre e.2) nondegenerate
        (joinedShake G e.2) (template t) cred (wallet e.2) view h s b q (early e.2) (issues e.2) cost (late e.2)
    exact (four_first_accepting C num (FieldCells.extend F e.1) (Messages t) (Devices t e.2)
      (sel t e.2 _) (All t e.2) (Scores t) Config 0 work).2.2
  · exact joint_priced base date pm pairing bp2 profile key pol sign pre nondegenerate
      G template cred wallet view fits width C num F sel checkedMap seedChecks deviceChecks
      bits size entropy h s b q early issues cost late draw ν point inj
      (fun t _ hx => covered t (Finset.mem_union.mpr (.inl hx))) addressed scalarCut aliasCut

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
