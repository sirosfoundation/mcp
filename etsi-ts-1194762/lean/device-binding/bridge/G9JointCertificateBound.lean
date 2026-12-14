-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointRelease
import G9JointBreakOutputs

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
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
variable {r m : ℕ} (C : Cover r) (number : Coordinate r ≃ Fin m)
variable (F : Finset ByteArray)
local notation "ReturnedAt(" t "," e ")" => JointReturned base date pm pairing bp2 profile key pol sign
  (pre (Prod.snd e)) nondegenerate (joinedShake G (Prod.snd e)) (template t) cred (wallet (Prod.snd e))
  view fits (width t) C number (FieldCells.extend F (Prod.fst e))
local notation "Hit(" u ")" => interferes Prefix(u) Post(u) Messages (fun t => Devices t u) Scores

local notation "Trial" => ((t : T) × (_ : Occupancy.Environment F) × Response m Transcript(t))
local notation "Read(" t "," e "," z ")" => jointDecoder base date pm pairing bp2 profile
  (joinedShake G (Prod.snd e)) (template t) cred fits (width t) C number (FieldCells.extend F (Prod.fst e)) z
local notation "CollectAt(" t "," x "," H ")" => collectCandidates (profile := profile) (At(t,x)) date pm H pairing bp2
  (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(t,x))
  (fun _ xs => run (sign key.scalar (Record.domain x) xs) H) (ConfiguredBbsSigningKey.publicKey (Key(t,x))) key.point nondegenerate pol
local notation "ReaderAt(" t "," x "," H ")" => readIssuanceCertificate (profile := profile) (At(t,x)) date pm H pairing bp2
  (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(t,x))
  (fun _ xs => run (sign key.scalar (Record.domain x) xs) H) (ConfiguredBbsSigningKey.publicKey (Key(t,x))) key.point nondegenerate pol
local notation "ValidAt(" t "," x "," H ")" => CertificateValid (profile := profile) (At(t,x)) date pm H pairing bp2
  (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(t,x))
  (fun _ xs => run (sign key.scalar (Record.domain x) xs) H) (ConfiguredBbsSigningKey.publicKey (Key(t,x))) key.point nondegenerate pol (@id ByteArray)
local notation "Outcome(" e ")" => PublicFour.sha C number (FieldCells.extend F (Prod.fst e))

/-- The monitor projects the same returned tuple into all the games. -/
def answers (y : Trial) : Candidates L :=
  let t := y.1
  let e := y.2.1
  let z := y.2.2
  let H := Outcome(e) z.1.1
  let x := z.1.2.1.1
  CollectAt(t,x,H) (x.signed.map Prod.fst) Read(t,e,z)

/-- Use the existing certificate reader and check its exact returned pair
against the original registered run and the original successful log. -/
def hasCertificate (y : Trial) : Prop :=
  let t := y.1
  let e := y.2.1
  let z := y.2.2
  let H := Outcome(e) z.1.1
  let x := z.1.2.1.1
  let log := x.signed.map Prod.fst
  let w := Read(t,e,z)
  ∃ c, ReaderAt(t,x,H) ((),log,(template t).nonce,w) = some c ∧
    w = some (c.original,c.siblings) ∧ ValidAt(t,x,H) () log (template t).nonce c

local notation "Out" => answers base date pm pairing bp2 profile key pol sign nondegenerate
  G template cred fits width C number F
local notation "Valid" => hasCertificate base date pm pairing bp2 profile key pol sign nondegenerate
  G template cred fits width C number F

theorem decoded_alternatives (y : Trial) (ret : ReturnedAt(y.1,y.2.1) y.2.2) :
    Valid y ∨ Candidates.Wins base.generators base.pedersen pol key.scalar
      y.2.2.1.2.1.1.domain (y.2.2.1.2.1.1.signed.map Prod.fst) (Out y) := by
  obtain ⟨t,e,z⟩ := y
  let H := Outcome(e) z.1.1
  let x := z.1.2.1.1
  obtain ⟨o,sib,eq,outcome⟩ :=
    jointDecoder_outcome base date pm pairing bp2 profile key pol sign (pre e.2)
      nondegenerate (joinedShake G e.2) (template t) cred (wallet e.2) view fits (width t)
      C number (FieldCells.extend F e.1) z ret
  rcases outcome with ⟨c,read,ho,hs,valid⟩ | bad
  · left
    refine ⟨c,?_,?_,valid⟩
    · change ReaderAt(t,x,H) ((),x.signed.map Prod.fst,(template t).nonce, Read(t,e,z)) = some c
      rw [eq]
      exact read
    · change Read(t,e,z) = some (c.original,c.siblings)
      exact eq.trans (congrArg some (Prod.ext ho hs)).symm
  · right
    change Candidates.Wins base.generators base.pedersen pol key.scalar x.domain
      (x.signed.map Prod.fst) (CollectAt(t,x,H) (x.signed.map Prod.fst) Read(t,e,z))
    rw [eq]
    exact concrete_break (profile := profile) (At(t,x)) date pm H pairing bp2
      (InnerDigestSigning.p256Representative ∘ H) (pure ()) (fun _ => Key(t,x))
      (fun _ xs => run (sign key.scalar (Record.domain x) xs) H) (ConfiguredBbsSigningKey.publicKey (Key(t,x))) key.point nondegenerate pol
      () (x.signed.map Prod.fst) o sib bad

/-- Recovery of the checked original certificate in the physical experiment.
Issuance events are explicit. The four remaining advantages are measured
in the fixed-generator and attribute-encoding experiments. -/
theorem joint_certificate_bound (sel : ∀ t u o, Selection C o (Devices t u))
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
    let game := schedule C number F Messages Devices All sel Scores draw
    Pr{let z ← game}[Scores z.1 z.2.2.1.2.1 = true ∧ ¬ Valid z] ≤
      Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν +
      candidateLoss game base.generators base.pedersen pol key.scalar
        (fun y => y.2.2.1.2.1.1.domain) (fun y => y.2.2.1.2.1.1.signed.map Prod.fst) Out := by
  intro p l game
  exact candidate_bound game base.generators base.pedersen pol key.scalar
    (fun y => y.2.2.1.2.1.1.domain) (fun y => y.2.2.1.2.1.1.signed.map Prod.fst) Out
    (fun z => Scores z.1 z.2.2.1.2.1 = true) (fun z => ReturnedAt(z.1,z.2.1) z.2.2) Valid _
    (joint_priced base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred
      wallet view fits width C number F sel checkedMap seedChecks deviceChecks bits size entropy
      h s b q early issues cost late draw ν point inj covered addressed scalarCut aliasCut)
    (decoded_alternatives base date pm pairing bp2 profile key pol sign pre nondegenerate G template cred
      wallet view fits width C number F)

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
