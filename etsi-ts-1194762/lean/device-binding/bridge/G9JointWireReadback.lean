-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointWireReplay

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
local notation "Accept(" z ")" => score (profile := profile) (At((z).1)) date pm pairing bp2 fits (z).2.2
local notation "Payload(" z ")" => scalarMessage (At((z).1)) date pm pairing bp2 (z).2.2
local notation "Frame(" z ")" => deviceFrame (At((z).1)) date pm Req((z).1) width (z).2.2
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

local notation "Orig(" x "," H ")" => (fun o : RegisteredWireOutput (At(x)) date pm H =>
  RegisteredWireOutput.original o)
local notation "Wide(" x "," H ")" => (fun o : RegisteredWireOutput (At(x)) date pm H =>
  RegisteredWireOutput.width o)
local notation "Ports(" x "," H ")" => registeredScalarPorts (At(x)) pairing bp2
  (Orig(x,H)) (Wide(x,H)) date pm (originalScalarReads (At(x)) date pm H)
local notation "Address(" x "," H ")" => keys (deviceCodec (At(x))) (Ports(x,H))
  (runtimeDevicePort (At(x)) (Orig(x,H)))

private theorem saved_post {A : Type} {B : A → Type} (P : OracleComp RawSHA A)
    (Q : (a : A) → OracleComp RawSHA (B a)) (H : PublicSHA)
    (z : Saved B) (got : z = run (both P Q) H) :
    z.2.2 = run (Q z.1) H := by
  rw [got,both_exact]

/-- Reread the wallet bytes under the table that produced the observed result.
This uses the actual installed issuer, with the signing algorithm interpreted
at that same table. The verifier need never consult its signing interface. -/
theorem joined_readback (H : PublicSHA) (z : Transcript) (got : z = run Joined H) :
    let x := z.1
    Accept(z) = true →
    ∃ o : RegisteredWireOutput (At(x)) date pm H,
      decode (At(x)) date pm (Req(x)) H z.2.2 = some o ∧
      realLayoutOriginalAccepted (profile := profile) (At(x)) date pm H pairing bp2
        (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(x))
        (fun _ xs => run (sign key.scalar x.domain xs) H) (Key(x)).publicKey key.point nondegenerate
        (@id ByteArray) () template.nonce
        (o,publicWords (profile := profile) (At(x)) date pm H pairing bp2 G fits o) ∧
      (∀ i, publicCheckAt (profile := profile) (At(x)) date pm H pairing bp2 G fits i o) ∧
      (∀ i : Fin 3, Address(x,H) i.castSucc o = .inl (mixedScalarDST i,Payload(z) i)) ∧
      Address(x,H) 3 o = .inr (Frame(z)).key := by
  intro x
  have observed : z.2.2 = run (Client(x)) H := saved_post Prefix Post H z got
  rw [observed]
  exact readback (profile := profile) (At(x)) date pm pairing bp2 (pure ())
    (fun _ => Key(x)) (fun _ xs => run (sign key.scalar x.domain xs) H) (Key(x)).publicKey
    key.point nondegenerate (@id ByteArray) G fits Req(x) RunWallet(x) () template.nonce
    width key.point rfl H

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
