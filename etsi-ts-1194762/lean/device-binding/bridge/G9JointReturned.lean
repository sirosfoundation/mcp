-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointPartners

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

local notation "Prefix" => setup base bp2 key pol sign pre
local notation "At(" x ")" => atSetup base template cred x
local notation "Req(" x ")" => requestAt template cred x
local notation "Key(" x ")" => installed base bp2 key template cred x
local notation "RunWallet(" x ")" => wallet (Record.state x) Req(x)
local notation "Client(" x ")" => client (profile := profile) (At(x)) date pm pairing bp2
  (pure ()) (fun _ => Key(x)) (fun _ => view (Record.domain x)) (ConfiguredBbsSigningKey.publicKey (Key(x)))
  key.point nondegenerate G Req(x) RunWallet(x)
local notation "Verified" => (fun x : Record L State => Result (At(x)) date pm)
local notation "Transcript" => Saved Verified
local notation "Accept(" z ")" => score (profile := profile) (At(Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" z ")" => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" z ")" => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Prod.snd (Sigma.snd z))
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

local notation "Messages" => (fun z : Transcript => Payload(z))
local notation "Frames" => (fun z : Transcript => Frame(z))
local notation "Scores" => (fun z : Transcript => Accept(z))
local notation "Devices" => selected Joined Frames
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits

variable {b m : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin m) (outside : PublicSHA)
local notation "MsgAt" => (fun x : Record L State => scalarMessage (At(x)) date pm pairing bp2)
local notation "DevAt" => (fun x : Record L State => deviceFrame (At(x)) date pm Req(x) width)
local notation "ScoreAt" => (fun x : Record L State => score (profile := profile) (At(x)) date pm pairing bp2 fits)
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (pol.encode (M (base.layout.layout.limbsSignedIndex j)))))

/-- The nonces, issuer state and log are those of this search. The
certificate or named break is for the original verifier output and the
four recorded responses, read back under their respective physical tables. -/
def JointReturned (z : Response m Transcript) : Prop :=
  let H := PublicFour.sha C number outside z.1.1
  let a := z.1.2.1
  let x := a.1
  a = run Joined H ∧ a.2.1 = tableQueryLog Prefix H ∧
  AllSigned pol (sign key.scalar x.domain) H x.signed ∧
  NamesSchema Req(x) base.scope.issuerSchema H ∧
  x.domain = bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag)) ∧
  ∃ rs : PublicRounds.Siblings 4 BindingDigest (Verified x),
    z.1.2.2 = some (fun i => retain a (rs i)) ∧
    Returned (profile := profile) (At(x)) date pm pairing bp2 (pure ())
      (fun _ => Key(x)) (fun _ xs => run (sign key.scalar x.domain xs) H)
      (Key(x)).publicKey key.point nondegenerate pol (@id ByteArray) G fits (MsgAt x) (DevAt x)
      (decode (At(x)) date pm Req(x)) () (x.signed.map Prod.fst) template.nonce
      C number outside ((z.1.1,a.2.2,some rs),z.2)

theorem joined_returned (checkedMap : base.disclosures = pol.readDisclosed)
    (seedChecks : ∀ M, pol.admits M → ∀ i,
      pol.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, pol.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (z : Response m Transcript) (accepted : Scores z.1.2.1 = true)
    (fresh : NoPrior (PublicFour.sha C number outside z.1.1) Messages Devices z.1.2.1)
    (partners : Partners C number outside Messages Devices Joined Scores Config z) :
    JointReturned base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred
      wallet view fits width C number outside z := by
  let H := PublicFour.sha C number outside z.1.1
  let a := z.1.2.1
  let x := a.1
  have got : a = run Joined H := partners.1
  have original := joined_signed base date pm pairing bp2 profile key pol sign pre nondegenerate
    G template cred wallet view H
  dsimp only at original
  rw [← got] at original
  obtain ⟨⟨signed,names,domain⟩,trace⟩ := original
  obtain ⟨rs,retained,frozen⟩ := saved_partners Prefix Post MsgAt DevAt ScoreAt Config
    C number outside z fresh partners
  refine ⟨got,trace,signed,names,domain,rs,retained,?_⟩
  have hlog : ∀ M ∈ x.signed.map Prod.fst, pol.admits M := by
    intro M mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact (signed r hr).1
  let signer := fun (_ : Unit) xs => run (sign key.scalar x.domain xs) H
  have reader := readback (profile := profile) (At(x)) date pm pairing bp2 (pure ())
    (fun _ => Key(x)) signer (Key(x)).publicKey key.point nondegenerate (@id ByteArray)
    G fits Req(x) RunWallet(x) () template.nonce width key.point rfl
  exact returned_of_partners (profile := profile) (At(x)) date pm pairing bp2 (pure ())
    (fun _ => Key(x)) signer (Key(x)).publicKey key.point nondegenerate pol (@id ByteArray)
    G fits (MsgAt x) (DevAt x) (decode (At(x)) date pm Req(x)) (Client(x)) (ScoreAt x)
    () (x.signed.map Prod.fst) template.nonce C number outside checkedMap seedChecks
    deviceChecks hlog reader ((z.1.1,a.2.2,some rs),z.2) accepted frozen

/-- On support the comparison already certifies original acceptance.
The only additional exceptional cases are the explicit prior hit, scalar
collision, device alias and heavy root events. -/
theorem joined_returned_support (checkedMap : base.disclosures = pol.readDisclosed)
    (seedChecks : ∀ M, pol.admits M → ∀ i,
      pol.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, pol.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
   (s : Selection C outside Devices) (cut : ℕ)
    (z : Response m Transcript) (seen : z ∈ support (joint C number outside Messages Devices s Joined Scores))
    (ok : PublicRounds.Matched (PublicRounds.atIndex (pick C number outside Messages Devices s))
      (comparison C number outside Messages Devices Joined Config cut) z)
    (fresh : NoPrior (PublicFour.sha C number outside z.1.1) Messages Devices z.1.2.1)
    (clean : ¬ ScalarCollision C number outside Messages z)
    (distinct : ¬ DeviceAlias C number outside Devices z)
    (small : ¬ Heavy C number outside Devices Config cut z) :
    JointReturned base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred
      wallet view fits width C number outside z := by
  have accepted := (PublicRounds.search_sound (simulateQ (route C number outside) Joined) Scores
    (pick C number outside Messages Devices s)
    (comparison C number outside Messages Devices Joined Config cut) seen ok).2.1
  exact joined_returned base date pm pairing bp2 profile key pol sign pre nondegenerate G
    template cred wallet view fits width C number outside checkedMap seedChecks deviceChecks
    z accepted fresh (matched_partners C number outside Messages Devices s Joined Scores
      Config cut seen ok clean distinct small)

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
