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
local notation "Accept(" z ")" => score (profile := profile) (At(Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" z ")" => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" z ")" => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Prod.snd (Sigma.snd z))
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

/-! The existing numbered cover and marginal can be applied to an output
whose verifier type depends on the setup, retaining both issuer records
and all earlier raw calls. No conditioning on a successful presentation. -/

variable (prior : DigestWords → Before L State)
    (late : DigestWords → State → AnnexPresentationRequest → OracleComp RawSHA Presentation)

local notation "Program(" u ")" => both (setup base bp2 key pol sign (prior u))
  (fun x : Record L State => client (profile := profile) (At(x)) date pm pairing bp2
    (pure ()) (fun _ => Key(x)) (fun _ => view (Record.domain x))
    (ConfiguredBbsSigningKey.publicKey (Key(x))) key.point nondegenerate (joinedShake G u)
    Req(x) (late u (Record.state x) Req(x)))
local notation "All" => (fun u : DigestWords => Program(u))
local notation "Cells" => (fun z : Transcript => Payload(z))
local notation "Frames" => (fun z : Transcript => Frame(z))
local notation "Devices" => (fun u : DigestWords => selected Program(u) Frames)
local notation "Scores" => (fun z : Transcript => Accept(z))
local notation "Cfg" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits

theorem joined_marginal :
    ∃ (b : ℕ) (C : Cover b) (m : ℕ) (number : Coordinate b ≃ Fin m)
      (sel : ∀ u H, Selection C H (Devices u)),
    ∀ F : Finset ByteArray, Occupancy.fullKeys C number Cells Devices All Cfg ⊆ F →
      let E := Occupancy.attempt C number Cells Devices All sel Scores F
      let J := Occupancy.after (X := fun _ => Response m Transcript) E
      (fun z => (z.1.2,z.2.1.2.1)) <$> J =ᵈ
        (do let u ← $ᵗ DigestWords
            let a ← runPublic (publicBbsReader Program(u)) (fun _ => none)
            pure (u,a.1)) := by
  obtain ⟨b,C,m,⟨number,sel⟩⟩ := selected_numbered_cover All Frames
  exact ⟨b,C,m,number,sel,fun F h =>
    Occupancy.attempt_marginal C number Cells Devices All sel Scores F Cfg h⟩

/-- Deleting the observer log is an equality of raw oracle programs,
including duplicate calls. It does not merely preserve successful runs. -/
theorem forget_record {A : Type} (P : OracleComp RawSHA A) (log : RawSHA.QueryLog) :
    Prod.fst <$> record P log = P := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure a => simp [record]
  | query_bind t next ih =>
    have step : (recordRead t).run log = (do
      let x ← RawSHA.query t
      pure (x, log ++ [⟨t,x⟩])) := rfl
    simp only [record,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,step,
      bind_assoc,pure_bind,map_bind]
    exact bind_congr (fun x => ih x _)

theorem forget_prefix_reads {A : Type} {B : A → Type} (P : OracleComp RawSHA A)
    (Q : (a : A) → OracleComp RawSHA (B a)) :
    (fun z : Saved B => (⟨z.1,z.2.2⟩ : Sigma B)) <$> both P Q =
      (do let a ← P
          let b ← Q a
          pure ⟨a,b⟩) := by
  have law := forget_record P []
  unfold both
  conv => rhs; arg 1; rw [← law]
  simp only [bind_map_left,map_bind,map_pure]

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
