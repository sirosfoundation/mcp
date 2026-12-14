-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointWireReadback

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

/-- The selected SHA addresses, in the same order as the search. -/
def pivot {A : Type} (H : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
    (z : A) : Fin 4 → ByteArray :=
  Fin.snoc (fun j => cell H j (msg z j)) (preimage H (dev z).key)

/-- All prior queries include the schema and domain reads and any SHA
queries made by the pre-nonce strategy or its issuer calls. -/
def NoPrior {A : Type} {B : A → Type} (H : PublicSHA) (msg : Saved B → Fin 3 → ByteArray)
    (dev : Saved B → DeviceFrame) (z : Saved B) : Prop :=
  ∀ i, ¬ Prior (pivot H msg dev z i) z.2.1

section General

variable {A : Type} (H : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (z : A) (w : BindingDigest)

theorem scalar_pivot (j : Fin 3) :
    Function.update H (pivot H msg dev z j.castSucc) w = changeFirst H j (msg z j) w := by
  rw [pivot, Fin.snoc_castSucc]
  rfl

theorem device_pivot :
    Function.update H (pivot H msg dev z 3) w = substitute H (dev z).key w := by
  change Function.update H (pivot H msg dev z (Fin.last 3)) w = _
  rw [pivot, Fin.snoc_last]
  rfl

/-- Each of the four possible replacements retains the signed message
digest. For the device replacement the root itself becomes the new word. -/
theorem pivot_message (i : Fin 4) :
    Function.update H (pivot H msg dev z i) w (dev z).key.1 = H (dev z).key.1 := by
  cases i using Fin.lastCases with
  | last =>
    change Function.update H (pivot H msg dev z 3) w _ = _
    rw [device_pivot]
    exact substitute_message H (dev z) w
  | cast j =>
    rw [scalar_pivot]
    apply Function.update_of_ne
    intro same
    have long : 108 < (dev z).key.1.size :=
      registeredMessage_long _ _ _ (dev z).nonceLen
    rw [same] at long
    exact (Nat.not_lt.mpr (short j (H (b0Key (msg z j) (mixedScalarDST j))))) long

theorem pivot_root :
    fixedRoot (Function.update H (pivot H msg dev z 3) w) (dev z).key = w := by
  rw [device_pivot]
  exact substitute_root H (dev z) w

end General

/-- Preservation of the saved prefix applies at every slot. Nothing
about the outcome of the new phase-two run is assumed. -/
theorem resume_at {A : Type} {B : A → Type} (pre : OracleComp RawSHA A)
    (post : (x : A) → OracleComp RawSHA (B x)) (H : PublicSHA) (z : Saved B)
    (got : z = run (both pre post) H) (pos : ByteArray) (w : BindingDigest)
    (free : ¬ Prior pos z.2.1) :
    let H' := Function.update H pos w
    run pre H' = z.1 ∧ tableQueryLog pre H' = z.2.1 ∧
    run (both pre post) H' = (⟨z.1,z.2.1,run (post z.1) H'⟩ : Saved B) := by
  subst z
  refine ⟨?_, ?_, resume pre post H pos w free⟩
  · rw [both_exact] at free ⊢
    exact (stable_record pre H pos w free).2
  · rw [both_exact] at free ⊢
    exact (stable_record pre H pos w free).1

/-- The unchanged record determines the actual issuer key, schema name,
domain, policy, selected request and signed log for each sibling. The DATE
and PM configurations, including the scope callbacks, are fixed arguments of
the original client. SHA-derived setup outside this program is separate. -/
theorem joined_replay (H : PublicSHA) (z : Transcript) (got : z = run Joined H)
    (i : Fin 4) (w : BindingDigest) (free : ¬ Prior (pivot H Messages Devices z i) z.2.1) :
    let H' := Function.update H (pivot H Messages Devices z i) w
    run Prefix H' = z.1 ∧ tableQueryLog Prefix H' = z.2.1 ∧
    run Joined H' = (⟨z.1,z.2.1,run (Client(z.1)) H'⟩ : Transcript) ∧
    AllSigned pol (sign key.scalar z.1.domain) H' z.1.signed ∧
    NamesSchema Req(z.1) base.scope.issuerSchema H' ∧
    z.1.domain = bbsScalarView (toFieldWord (fixedExpand H' (bytes (configuredDomainPayload base)) issuerDomainTag)) ∧
    H' (Frame(z)).key.1 = H (Frame(z)).key.1 := by
  intro H'
  obtain ⟨same, logEq, next⟩ := resume_at Prefix Post H z got (pivot H Messages Devices z i) w free
  have signed := setup_signed base bp2 key pol sign pre H'
  have names := (setup_names base bp2 key pol sign pre template cred H').1
  have domain := congrArg Record.domain (setup_exact base bp2 key pol sign pre H')
  dsimp only at signed
  change run Prefix H' = z.1 at same
  rw [same] at signed names domain
  refine ⟨same, logEq, next, signed, names, domain, ?_⟩
  have chosen : Devices z = Frame(z) := by rw [got, selected_run]
  have msg := pivot_message H Messages Devices z w i
  exact (congrArg H' (congrArg (fun x : DeviceFrame => x.key.1) chosen.symm)).trans
    (msg.trans (congrArg H (congrArg (fun x : DeviceFrame => x.key.1) chosen)))

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
