-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9TableSetup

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

/-! Each phase-two call receives the reconstructed, nonce-bearing request.
The verifier's legacy signer parameter is computationally irrelevant.
All calls to the actual issuing algorithm are confined to the prefix. -/

theorem post_sign_independent (x : Record L State)
    (other : BLSScalar → (Fin L → BLSScalar) → Option Signature) :
    Client(x) =
      client (profile := profile) (At(x)) date pm pairing bp2
        (pure ()) (fun _ => Key(x)) (fun _ => other x.domain) (ConfiguredBbsSigningKey.publicKey (Key(x)))
        key.point nondegenerate G Req(x) RunWallet(x) := by
  rfl

theorem joined_budget (h s b q : ℕ)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) h)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s)
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True) q) :
    IsQueryBoundP Joined (fun _ => True)
      ((4+h+s*b) + (q + (limbs * base.transfer.reps + 19 + nativePaQueries profile))) := by
  apply both_budget _ _ _ _ (setup_budget _ _ _ _ _ _ _ _ _ early issues cost)
  intro x
  exact client_cost (profile := profile) (At(x)) date pm pairing bp2 (pure ())
    (fun _ => Key(x)) (fun _ => view x.domain) (ConfiguredBbsSigningKey.publicKey (Key(x))) key.point nondegenerate G
    Req(x) RunWallet(x) q (late _ _)

theorem join_prefix_fact {A : Type} {B : A → Type} (P : OracleComp RawSHA A)
    (Q : (a : A) → OracleComp RawSHA (B a)) (H : PublicSHA) (ok : A → Prop)
    (h : ok (run P H)) : ok (run (both P Q) H).1 ∧
      (run (both P Q) H).2.1 = tableQueryLog P H := by
  rw [both_exact]
  exact ⟨h,rfl⟩

theorem joined_signed (H : PublicSHA) :
    let z := run Joined H
    (AllSigned pol (sign key.scalar z.1.domain) H z.1.signed ∧
      NamesSchema (Req(z.1)) base.scope.issuerSchema H ∧
      z.1.domain = bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))) ∧
      z.2.1 = tableQueryLog Prefix H := by
  apply join_prefix_fact Prefix Post H (fun x =>
    AllSigned pol (sign key.scalar x.domain) H x.signed ∧
    NamesSchema (Req(x)) base.scope.issuerSchema H ∧
    x.domain = bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag)))
  exact ⟨setup_signed base bp2 key pol sign pre H,
    (setup_names base bp2 key pol sign pre template cred H).1,
    congrArg Record.domain (setup_exact base bp2 key pol sign pre H)⟩

/-- Slot zero uses the BBS proof's actual retained first-message payload.
A hit earlier in the prefix is visible. No output is resampled or dropped. -/
theorem joined_bbs_replay (H : PublicSHA) (w : BindingDigest) :
    let z := run Joined H
    let text := Payload(z) 0
    let pos := cell H 0 text
    let H' := changeFirst H 0 text w
    let pair := replayBbs Prefix Post (fun a : Transcript => Payload(a) 0) H w
    pair.1 = z ∧ (pair.2 = none ↔ Prior pos z.2.1) ∧
      (¬ Prior pos z.2.1 →
        run Prefix H' = z.1 ∧ tableQueryLog Prefix H' = z.2.1 ∧
        pair.2 = some (run Joined H') ∧
        run Joined H' = (⟨z.1,z.2.1,run (Client(z.1)) H'⟩ : Transcript) ∧
        H' pos = w ∧
        H' (b0Key text (mixedScalarDST 0)) = H (b0Key text (mixedScalarDST 0)) ∧
        simulateQ (Signing.Table.fixed H') (expand text (mixedScalarDST 0)) =
          pure (output w (H (blockKey ((H (b0Key text (mixedScalarDST 0))).val ^^^ w.val) 2
            (mixedScalarDST 0))))) := by
  intro z text pos H' pair
  have pairEq := replayBbs_exact Prefix Post (fun a : Transcript => Payload(a) 0) H w
  refine ⟨pairEq.1,pairEq.2.1,fun fresh => ?_⟩
  obtain ⟨a,b,c⟩ := pairEq.2.2 fresh
  exact ⟨a,b,c,resume Prefix Post H pos w fresh,scalarReplay_recomputed H 0 text w⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
