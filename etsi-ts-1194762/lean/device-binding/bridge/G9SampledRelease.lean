-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledRecovery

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

/-- End-to-end recovery in the physical four-entry experiment, for a
publicly configured sampled issuer. One finite support gives the exact
original marginal, the unconditional raw evaluation count and the
certificate bound. The two issuer advantages are averaged over the same
tape law, with the original public table used by the signing oracle.
The evaluation count is not total running time or a signing-history
claim. All non-nonce private tapes are fixed. -/
theorem sampled_covered_recovery [Fintype T]
    (checkedMap : base.disclosures = pol.readDisclosed)
    (seedChecks : ∀ M, pol.admits M → ∀ i,
      pol.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, pol.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (bits : base.transfer.bc ≤ 256)
    (size : limbs * base.transfer.reps ≤ 65536)
    (entropy : 128 ≤ base.transfer.bc * base.transfer.reps)
    (h s b q : ℕ)
    (early : ∀ pk u a d, IsQueryBoundP (pre pk u a d) (fun t => t.isLeft = true) h)
    (issues : ∀ pk u a d, IsQueryBoundP (pre pk u a d) (fun t => t.isRight = true) s)
    (cost : ∀ (x : Secret bp2) d xs, IsQueryBoundP (sign x.val d xs) (fun _ => True) b)
    (late : ∀ pk u state req, IsQueryBoundP (wallet pk u state req) (fun _ => True) q)
    (draw : ProbComp T) (ν : ℝ≥0∞) (point : ∀ t, Pr{let x ← draw}[x = t] ≤ ν)
    (inj : Function.Injective (fun t => (template t).nonce))
    (scalarCut aliasCut : ℕ) :
    let p := 4 + h + s*b
    let l := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
    ∃ (r : ℕ) (C : Cover r) (m : ℕ) (num : Coordinate r ≃ Fin m)
      (sel : Select(C)) (F : Finset ByteArray),
      CoverAll(C,num,F) ∧ EarlyAll(F) ∧
      (∀ (x : Secret bp2) t, (fun a => (a.1.2, a.2.1.2.1)) <$>
        Occupancy.after (X := fun _ => Response m Transcript(x,t))
          (Occupancy.attempt C num (Messages(x) t) (Devices(x) t) (All(x) t) (sel x t) (Scores(x) t) F) =ᵈ
        (do let u ← $ᵗ DigestWords
            let a ← runPublic (publicBbsReader (All(x) t u)) (fun _ => none)
            pure (u,a.1))) ∧
      (∀ (x : Secret bp2) t (e : Occupancy.Environment F), expRuns
        (Occupancy.attempt C num (Messages(x) t) (Devices(x) t) (All(x) t) (sel x t) (Scores(x) t) F e)
        ≤ 1 + ((p+l+4 : ℕ) : ℝ≥0∞)) ∧
      (let tapes := drawTape F m draw
       let H := tableAt (T := T) C num F
       let π := earlyAt (T := T) (m := m) pre F
       let ψ := resumeAt base date pm pairing bp2 profile G template cred wallet fits width C num F
       Pr{let v ← (keys >>= fun x => failed Base(x) date pm pairing bp2 profile Cert(x) pol sign
          (pre PK(x)) nondegenerate G template Cred(x) (wallet PK(x)) view fits width C num F
          (sel x) draw)}[v = true] ≤
         otherLoss base.generators base.pedersen pol
           (keys >>= fun x => outputs Base(x) date pm pairing bp2 profile Cert(x) pol sign
            (pre PK(x)) nondegenerate G template Cred(x) (wallet PK(x)) view fits width C num F
            (sel x) draw) +
         (Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν) +
         (adv (tapes >>= fun w => forgeGame base bp2 keys pol sign (π w) (H w) (ψ w)) +
          adv (tapes >>= fun w => keyGame base bp2 keys pol sign (π w) (H w) (ψ w)))) := by
  intro p l
  obtain ⟨r,C,m,num,sel,F,covered,addressed⟩ :=
    common_footprint base date pm pairing bp2 profile pol sign pre G template cred wallet fits width
  refine ⟨r,C,m,num,sel,F,covered,addressed,?_,?_,?_⟩
  · intro x t
    exact Occupancy.attempt_marginal C num (Messages(x) t) (Devices(x) t) (All(x) t)
      (sel x t) (Scores(x) t) F Config (covered x t)
  · intro x t e
    have work : IsQueryBoundP (All(x) t e.2) (fun _ => True) (p+l) :=
      joined_budget Base(x) date pm pairing bp2 profile Cert(x) pol sign (pre PK(x) e.2)
        nondegenerate (joinedShake G e.2) (template t) Cred(x) (wallet PK(x) e.2) view h s b q
        (early PK(x) e.2) (issues PK(x) e.2) (cost x) (late PK(x) e.2)
    exact (four_first_accepting C num (FieldCells.extend F e.1) (Messages(x) t) (Devices(x) t e.2)
      (sel x t e.2 _) (All(x) t e.2) (Scores(x) t) Config 0 work).2.2
  · exact sampled_recovery base date pm pairing bp2 profile keys pol sign pre nondegenerate
      G template cred wallet view fits width C num F sel checkedMap seedChecks deviceChecks
      bits size entropy h s b q early issues cost late draw ν point inj covered addressed scalarCut aliasCut

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
