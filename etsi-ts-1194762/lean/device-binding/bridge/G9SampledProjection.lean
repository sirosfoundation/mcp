-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledEvent

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L k : Nat} {State : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : template.nonce.size = 32)

local notation "At(" x ")" => atSetup base template cred x
local notation "Req(" x ")" => requestAt template cred x
local notation "Key(" x ")" => installed base bp2 key template cred x
local notation "Verified" => (fun x : Record L State => Result (At(x)) date pm)
local notation "Transcript" => Saved Verified

local notation "Payload(" z ")" => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" z ")" => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Prod.snd (Sigma.snd z))

local notation "Messages" => (fun z : Transcript => Payload(z))
local notation "Frames" => (fun z : Transcript => Frame(z))

variable {b m : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin m) (outside : PublicSHA)

local notation "Pub" => (fun x : Record L State =>
  publicClient (profile := profile) (At(x)) date pm pairing bp2 G Req(x) (wallet (Record.state x) Req(x)))
local notation "Pay" => (fun z : Sigma Verified => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Sigma.snd z))
local notation "Dev" => (fun z : Sigma Verified => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Sigma.snd z))
local notation "Ok" => (fun z : Sigma Verified => score (profile := profile) (At(Sigma.fst z)) date pm pairing bp2 fits (Sigma.snd z))
local notation "Table(" c ")" => PublicFour.sha C number outside c
local notation "Decode" => jointDecoder base date pm pairing bp2 profile G template cred fits width C number outside
local notation "Init" => setup base bp2 key pol sign pre
local notation "Device" => selected (both Init Pub) Frames

def project (z : Response m Transcript) : Guess L :=
  guess (profile := profile) (At(z.1.2.1.1)) date pm Table(z.1.1) pairing bp2 (Decode z)

local notation "Read" => project base date pm pairing bp2 profile G template cred fits width C number outside

private theorem sibling_blank (x : Record L State) (H : PublicSHA) (y : Transcript) :
    decodeSibling base date pm template cred x H (blank (withoutTrace y)) =
    decodeSibling base date pm template cred x H y := by
  obtain ⟨a,l,r⟩ := y
  cases r <;> rfl

theorem project_erase (z : Response m Transcript) : Read (erase z) = Read z := by
  obtain ⟨⟨c,a,rs⟩,cnt⟩ := z
  cases rs with
  | none => rfl
  | some rs =>
    have hs (x : Record L State) (H : PublicSHA) (i : Fin 4) :
        decodeSibling base date pm template cred x H
          ⟨(rs i).2.1, [], (rs i).2.2.2⟩ =
        decodeSibling base date pm template cred x H (rs i).2 :=
      sibling_blank base date pm template cred x H (rs i).2
    simp only [project,erase,Option.map_some,jointDecoder,Option.bind_eq_bind,Option.bind_some,hs,
      siblingTable,PublicRounds.projectSiblings,blank,withoutTrace]

/-- The suffix of the public adversary. Its only private input is its
own replay randomness. No issuer or auxiliary log is supplied. -/
def suffixRun (c : Words m) (x : Record L State) : ProbComp (Guess L) :=
  Read <$> resumePublic Pub C number outside Pay Dev Ok c x

local notation "Suffix" => suffixRun base date pm pairing bp2 profile G template cred wallet fits width C number outside
local notation "Event(" z ")" => issuerWin base pol key.scalar (Sigma.fst (Prod.fst (Prod.snd (Prod.fst z)))) (Read z)
local notation "Fresh(" z ")" => NoPrior Table(Prod.fst (Prod.fst z)) Messages Device (Prod.fst (Prod.snd (Prod.fst z)))

theorem public_projection (sel : Selection C outside Device) :
    Pr{let z ← PublicFour.joint C number outside Messages Device sel (both Init Pub) (Ok ∘ withoutTrace)}[Fresh(z) ∧ Event(z)] ≤
    Pr{let v ← (($ᵗ (Words m) : ProbComp _) >>= fun c =>
      let a := run Init Table(c)
      (fun z => decide (issuerWin base pol key.scalar a z)) <$> Suffix c a)}[v = true] := by
  exact projected_event Init Pub C number outside Pay Dev Ok Read (issuerWin base pol key.scalar)
    sel (project_erase base date pm pairing bp2 profile G template cred fits width C number outside)

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
