-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledCover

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

variable {r m : ℕ} (C : Cover r) (num : Coordinate r ≃ Fin m) (F : Finset ByteArray)
local notation "Tape" => (T × Occupancy.Environment F × Words m)

def tableAt (w : Tape) : PublicSHA :=
  PublicFour.sha C num (FieldCells.extend F w.2.1.1) w.2.2

def earlyAt (w : Tape) (pk : PublicPoint) := pre pk w.2.1.2

def resumeAt (w : Tape) (pk : PublicPoint) : Record L State → ProbComp (Guess L) :=
  suffixRun (registered base pk) date pm pairing bp2 profile (joinedShake G w.2.1.2)
    (template w.1) (credential cred pk) (wallet pk w.2.1.2) fits (width w.1)
    C num (FieldCells.extend F w.2.1.1) w.2.2

local notation "External" => tableAt (T := T) C num F
local notation "Begin" => earlyAt (T := T) (m := m) pre F
local notation "Finish" => resumeAt base date pm pairing bp2 profile G template cred wallet fits width C num F
local notation "Step(" w ")" => reduce base pol (Begin w) (External w) (Finish w)
local notation "Forge(" w ")" => forgeGame base bp2 keys pol sign (Begin w) (External w) (Finish w)
local notation "Key(" w ")" => keyGame base bp2 keys pol sign (Begin w) (External w) (Finish w)
local notation "Failure(" x ")" => failed Base(x) date pm pairing bp2 profile Cert(x) pol sign
  (pre PK(x)) nondegenerate G template Cred(x) (wallet PK(x)) view fits width C num F
local notation "CandidatesAt(" x ")" => outputs Base(x) date pm pairing bp2 profile Cert(x) pol sign
  (pre PK(x)) nondegenerate G template Cred(x) (wallet PK(x)) view fits width C num F

/-- Each named issuer reduction uses only the original signing phase. -/
theorem signing_budgets (s : ℕ)
    (issues : ∀ pk u a d, IsQueryBoundP (pre pk u a d) (fun t => t.isRight = true) s)
    (w : Tape) (pk : PublicPoint) :
    IsQueryBoundP (Step(w) Prod.fst pk) (fun t => t.isRight = true) s ∧
    IsQueryBoundP (Step(w) Prod.snd pk) (fun t => t.isRight = true) s :=
  ⟨reduction_budget base pol (Begin w) (External w) (Finish w) Prod.fst s
      (fun p => issues p w.2.1.2) pk,
    reduction_budget base pol (Begin w) (External w) (Finish w) Prod.snd s
      (fun p => issues p w.2.1.2) pk⟩

/-- Original acceptance without a valid certificate for that same
presentation. The two issuer games share the original public-table law
with their respective signers. Neither has a replay signing oracle.
The non-issuer projections use the same unfiltered candidate law.
Both challenge profiles are allowed. -/
theorem sampled_recovery (sel : Select(C))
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
    (covered : CoverAll(C,num,F)) (addressed : EarlyAll(F))
    (scalarCut aliasCut : ℕ) :
    let p := 4 + h + s*b
    let l := q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)
    let tapes := drawTape F m draw
    Pr{let v ← keys >>= fun x => Failure(x) (sel x) draw}[v = true] ≤
      otherLoss base.generators base.pedersen pol
        (keys >>= fun x => CandidatesAt(x) (sel x) draw) +
      (Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν) +
      (adv (tapes >>= fun w => Forge(w)) + adv (tapes >>= fun w => Key(w))) := by
  intro p l tapes
  refine average_bound base bp2 keys pol sign tapes External Begin Finish
    (fun x => Failure(x) (sel x) draw) (fun x => CandidatesAt(x) (sel x) draw) _ ?_
  intro x
  exact fixed_bound Base(x) date pm pairing bp2 profile Cert(x) pol sign
    (pre PK(x)) nondegenerate G template Cred(x) (wallet PK(x)) view fits width C num F
    (sel x) checkedMap seedChecks deviceChecks bits size entropy h s b q (early PK(x))
    (issues PK(x)) (cost x) (late PK(x)) draw ν point inj
    (fun t _ hx => covered x t (Finset.mem_union.mpr (.inl hx))) (addressed x)
    scalarCut aliasCut

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
