-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointReturned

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
local notation "MsgAt" => (fun x : Record L State => scalarMessage (At(x)) date pm pairing bp2)
local notation "DevAt" => (fun x : Record L State => deviceFrame (At(x)) date pm Req(x) width)

/-- Assemble the four dependent values only if each individual read
succeeds. There is no search over certificates or opening witnesses. -/
def collectFour {T : Fin 4 → Type} (f : (i : Fin 4) → Option (T i)) : Option ((i : Fin 4) → T i) :=
  if all : ∀ i, (f i).isSome then some (fun i => (f i).get (all i)) else none

private theorem collectFour_some {T : Fin 4 → Type} (f : (i : Fin 4) → Option (T i))
    (r : (i : Fin 4) → T i) (h : ∀ i, f i = some (r i)) : collectFour f = some r := by
  have all : ∀ i, (f i).isSome := by intro i; rw [h]; rfl
  rw [collectFour,dite_eq_left all]
  exact congrArg some (funext fun i => Option.get_of_eq_some (all i) (h i))

/-- Sibling records may carry different dependent parse-time tables.
Use only their raw envelope and presentation bytes. The target request
and schema are those installed in the original run. -/
def decodeSibling (x : Record L State) (H : PublicSHA) (y : Transcript) :
    Option (RegisteredWireOutput (At(x)) date pm H) :=
  match y.2.2 with
  | none => none
  | some ⟨_, obs⟩ => readRegisteredWireOutput (At(x)) date pm H Req(x)
      obs.output.output.envelope obs.output.output.presentation

private theorem decodeSibling_retain (a : Transcript) (H : PublicSHA)
    (r : BindingDigest × Verified a.1) :
    decodeSibling base date pm template cred a.1 H (retain a r).2 =
      decode (At(a.1)) date pm Req(a.1) H r.2 := by
  obtain ⟨w,z⟩ := r
  cases z <;> rfl

local notation "Wire(" x "," H ")" => RegisteredWireOutput (At(x)) date pm H
local notation "Ports(" x "," H ")" => registeredScalarPorts (At(x)) pairing bp2
  (fun o : Wire(x,H) => RegisteredWireOutput.original o)
  (fun o : Wire(x,H) => RegisteredWireOutput.width o) date pm
  (originalScalarReads (At(x)) date pm H)
local notation "Decorated(" x "," H ")" => (Wire(x,H) ×
  (Fin 4 → MixedChallenge profile limbs base.transfer.reps base.transfer.bc))
local notation "Sibs(" x "," H ")" => (fun i : Fin 4 =>
  Proof (profile := profile) (deviceCodec (At(x))) (Ports(x,H)) i)

/-- Deterministic projection of the retained joint response. Only the
original and four returned wire observations, replacement digests and
public inputs are needed. No signing key or reduction test is an input. -/
def jointDecoder (z : Response m Transcript) :
    let H := PublicFour.sha C number outside z.1.1
    let x := z.1.2.1.1
    ExtOut Decorated(x,H) Sibs(x,H) :=
  let H := PublicFour.sha C number outside z.1.1
  let a := z.1.2.1
  let x := a.1
  do
    let rs ← z.1.2.2
    let o ← decode (At(x)) date pm Req(x) H a.2.2
    let F := siblingTable H Messages Frames a rs
    let r ← collectFour (fun i => decodeSibling base date pm template cred x (F i) (rs i).2)
    pure ((o,publicWords (profile := profile) (At(x)) date pm H pairing bp2 G fits o),
      publicReplayProofs (profile := profile) (At(x)) date pm H pairing bp2 fits F (fun _ => G) r)

/-- On a returned joint response the public projection succeeds. Both
branches of the replay outcome are for this exact projected pair and
the original list of successfully issued messages. -/
theorem jointDecoder_outcome (z : Response m Transcript)
    (h : JointReturned base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred
      wallet view fits width C number outside z) :
    let H := PublicFour.sha C number outside z.1.1
    let x := z.1.2.1.1
    ∃ o sib, jointDecoder base date pm pairing bp2 profile G template cred fits width C number outside z =
        some (o,sib) ∧
      ReplayOutcome (profile := profile) (At(x)) date pm H pairing bp2
        (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(x))
        (fun _ xs => run (sign key.scalar x.domain xs) H) (Key(x)).publicKey key.point nondegenerate
        pol (@id ByteArray) () (x.signed.map Prod.fst) template.nonce o sib := by
  intro H x
  let a := z.1.2.1
  obtain ⟨_,_,_,_,_,rs,retained,returned⟩ := h
  obtain ⟨o,other,center,eq,r,reads,win⟩ := returned
  change some rs = some other at eq
  cases Option.some.inj eq
  let F := siblingTable H (MsgAt x) (DevAt x) a.2.2 rs
  let f := fun i : Fin 4 => decodeSibling base date pm template cred x (F i) (retain a (rs i)).2
  have all : ∀ i, f i = some (r i) := fun i =>
    (decodeSibling_retain base date pm template cred a (F i) (rs i)).trans (reads i)
  refine ⟨_,_,?_,win⟩
  change decode (At(x)) date pm Req(x) H a.2.2 = some o at center
  unfold jointDecoder
  rw [retained]
  change (decode (At(x)) date pm Req(x) H a.2.2 >>= fun v =>
    collectFour f >>= fun rr =>
    some ((v,publicWords (profile := profile) (At(x)) date pm H pairing bp2 G fits v),
      publicReplayProofs (profile := profile) (At(x)) date pm H pairing bp2 fits F (fun _ => G) rr)) = _
  rw [center,collectFour_some f r all]
  rfl

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
