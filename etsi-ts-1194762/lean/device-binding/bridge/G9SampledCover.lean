-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledAverage

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxErrors 5
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L k : Nat} {State T : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (keys : ProbComp (Secret bp2)) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : PublicPoint → DigestWords → Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : T → AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : PublicPoint → DigestWords → State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : ∀ t, (template t).nonce.size = 32)


local notation "PK(" x ")" => publicKey bp2 x
local notation "Base(" x ")" => registered base PK(x)
local notation "Cert(" x ")" => material base bp2 x
local notation "Cred(" x ")" => credential cred PK(x)
local notation "Init(" x "," u ")" => setup Base(x) bp2 Cert(x) pol sign (pre PK(x) u)
local notation "At(" x "," t "," a ")" => atSetup Base(x) (template t) Cred(x) a
local notation "Req(" x "," t "," a ")" => requestAt (template t) Cred(x) a
local notation "After(" x "," u ")" => (fun t (a : Record L State) =>
  publicClient (profile := profile) (At(x,t,a)) date pm pairing bp2 (joinedShake G u) Req(x,t,a)
    (wallet PK(x) u (Record.state a) Req(x,t,a)))
local notation "Transcript(" x "," t ")" => Saved (fun a : Record L State => Result (At(x,t,a)) date pm)
local notation "All(" x ")" => (fun (t : T) (u : DigestWords) => both Init(x,u) (After(x,u) t))
local notation "Messages(" x ")" => (fun (t : T) (z : Transcript(x,t)) =>
  scalarMessage (At(x,t,Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z)))
local notation "Frames(" x "," t ")" => (fun z : Transcript(x,t) =>
  deviceFrame (At(x,t,Sigma.fst z)) date pm Req(x,t,Sigma.fst z) (width t) (Prod.snd (Sigma.snd z)))
local notation "Devices(" x ")" => (fun (t : T) (u : DigestWords) => selected (All(x) t u) Frames(x,t))
local notation "Scores(" x ")" => (fun (t : T) (z : Transcript(x,t)) =>
  score (profile := profile) (At(x,t,Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z)))
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (pol.encode (M (base.layout.layout.limbsSignedIndex j)))))
set_option quotPrecheck false
local notation "Select(" C ")" => (∀ (x : Secret bp2) t u o, Selection C o (Devices(x) t u))
local notation "CoverAll(" C "," num "," F ")" => (∀ (x : Secret bp2) t,
  Occupancy.fullKeys C num (Messages(x) t) (Devices(x) t) (All(x) t) Config ⊆ F)
local notation "EarlyAll(" F ")" => (∀ (x : Secret bp2) u t,
  priorKeys Init(x,u) After(x,u) Messages(x) (fun a => Devices(x) a u) t ⊆ F)

private theorem unionCover {D E : Type} [Fintype D] [Fintype E]
    (a : D → Finset ByteArray) (b : E → Finset ByteArray) :
    (∀ i, a i ⊆ Finset.univ.biUnion a ∪ Finset.univ.biUnion b) ∧
    (∀ i, b i ⊆ Finset.univ.biUnion a ∪ Finset.univ.biUnion b) := by
  constructor
  · intro i z hz
    exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩))
  · intro i z hz
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩))

/-- One table support for all possible issuer keys and all nonce tapes.
It cannot depend on the particular sampled key, trace or acceptance. -/
theorem common_footprint [Fintype T] :
    ∃ (r : ℕ) (C : Cover r) (m : ℕ) (num : Coordinate r ≃ Fin m)
      (_sel : Select(C)) (F : Finset ByteArray), CoverAll(C,num,F) ∧ EarlyAll(F) := by
  obtain ⟨r,C,m,⟨num,s⟩⟩ := dependentCover
    (X := fun w : Secret bp2 × T × DigestWords => Transcript(w.1,w.2.1))
    (fun w => All(w.1) w.2.1 w.2.2) (fun w => Frames(w.1,w.2.1))
  let a := fun w : Secret bp2 × T =>
    Occupancy.fullKeys C num (Messages(w.1) w.2) (Devices(w.1) w.2) (All(w.1) w.2) Config
  let b := fun w : Secret bp2 × T × DigestWords =>
    priorKeys Init(w.1,w.2.2) After(w.1,w.2.2) Messages(w.1) (fun t => Devices(w.1) t w.2.2) w.2.1
  refine ⟨r,C,m,num,(fun x t u => s (x,t,u)),(Finset.univ.biUnion a ∪ Finset.univ.biUnion b),?_,?_⟩
  · exact fun x t => (unionCover a b).1 (x,t)
  · exact fun x u t => (unionCover a b).2 (x,t,u)

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
