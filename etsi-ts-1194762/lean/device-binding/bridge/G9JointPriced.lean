-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9PriorAttempt
import G9JointReturned
import G9JointTrials
import G9JointWireMarginal

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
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

/-- Recovery is priced in the distribution containing the original prefix,
actual issuance and the sampled nonce. The returned event includes the
specific certificate or one of its five named break alternatives. -/
theorem joint_priced (sel : ∀ t u o, Selection C o (Devices t u))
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
    Pr{let z ← schedule C number F Messages Devices All sel Scores draw}[Scores z.1 z.2.2.1.2.1 = true ∧ ¬ ReturnedAt(z.1,z.2.1) z.2.2] ≤
      Occupancy.physicalLoss Config (p+l) scalarCut aliasCut + 4 * priorCharge p l ν := by
  intro p l
  have work (t : T) (u : DigestWords) : IsQueryBoundP (All t u) (fun _ => True) (p+l) :=
    joined_budget base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) (template t) cred (wallet u) view h s b q (early u) (issues u) cost (late u)
  have role (t : T) (u : DigestWords) (z : Transcript(t)) : Alias.Registered (Devices t u z).tail :=
    joined_registered base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) (template t) cred (wallet u) view (width t) z
  refine schedule_priced C number F Messages Devices All sel Scores Config bits size entropy covered
    role (p+l) work draw (fun t u => Hit(u) t) (4 * priorCharge p l ν) ?_
    (fun t e => ReturnedAt(t,e)) ?_ scalarCut aliasCut
  · intro u
    exact joined_first_hits base date pm pairing bp2 profile key pol sign (pre u) nondegenerate
      (joinedShake G u) template cred (wallet u) view fits width C number F h s b q
      (early u) (issues u) cost (late u) draw ν point inj (addressed u)
  · intro t e z ok safe partners
    let H := PublicFour.sha C number (FieldCells.extend F e.1) z.1.1
    have equality : z.1.2.1 = run (All t e.2) H := partners.1
    have fresh : NoPrior H (Messages t) (Devices t e.2) z.1.2.1 := by
      by_contra hit
      apply safe
      change Scores t (run (All t e.2) H) = true ∧ ¬ NoPrior H (Messages t) (Devices t e.2) (run (All t e.2) H)
      rw [← equality]
      exact ⟨ok,hit⟩
    exact joined_returned base date pm pairing bp2 profile key pol sign (pre e.2) nondegenerate
      (joinedShake G e.2) (template t) cred (wallet e.2) view fits (width t) C number (FieldCells.extend F e.1)
      checkedMap seedChecks deviceChecks z ok fresh partners

/-- A common physical address space exists before any table, nonce or
search tape is drawn. The transcript type may depend on the nonce. -/
theorem dependentCover {D : Type} [Fintype D] {X : D → Type}
    (P : (d : D) → OracleComp RawSHA (X d)) (frames : (d : D) → X d → DeviceFrame) :
    ∃ (b : ℕ) (C : Cover b) (m : ℕ),
      Nonempty ((Coordinate b ≃ Fin m) ×
        ((d : D) → (outside : PublicSHA) → Selection C outside (selected (P d) (frames d)))) := by
  let : ∀ d, Fintype (Set.range (run (P d))) := fun d => (finiteRuns (P d)).fintype
  let Input := ((d : D) × Set.range (run (P d))) × BindingDigest
  let addr (a : Input) := bindingAddress a.2 (frames a.1.1 a.1.2.val).key.2
  let : Fintype (Set.range addr) := (Set.finite_range addr).fintype
  let l := Fintype.card (Set.range addr)
  let eq : Set.range addr ≃ Fin l := Fintype.equivFin _
  let root : Fin l ↪ ByteArray := eq.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have formed : ∀ i, ∃ d tail, root i = bindingAddress d tail := by
    intro i
    obtain ⟨x,h⟩ := (eq.symm i).property
    exact ⟨x.2,(frames x.1.1 x.1.2.val).key.2,h.symm⟩
  let cover : Cover l := ⟨root,formed⟩
  have found (d : D) (o : PublicSHA) (x : X d) :
      ∃ i, cover.root i = preimage o (selected (P d) (frames d) x).key := by
    let a : Input := (⟨d,representative (P d) x⟩,o (selected (P d) (frames d) x).key.1)
    let k : Set.range addr := ⟨addr a,a,rfl⟩
    refine ⟨eq k,?_⟩
    change (eq.symm (eq k)).val = k.val
    rw [eq.symm_apply_apply]
  choose idx hits using found
  exact ⟨l,cover,_,⟨Fintype.equivFin _,fun d o => ⟨idx d o,hits d o⟩⟩⟩

/-- All roles and the auxiliary trials are covered simultaneously. -/
theorem joined_footprint [Fintype T] :
    ∃ (r : ℕ) (C : Cover r) (m : ℕ) (number : Coordinate r ≃ Fin m)
      (_sel : ∀ t u o, Selection C o (Devices t u)) (F : Finset ByteArray),
      (∀ t, Occupancy.fullKeys C number (Messages t) (Devices t) (All t) Config ⊆ F) ∧
      (∀ u t, priorKeys Prefix(u) Post(u) Messages (fun a => Devices a u) t ⊆ F) := by
  obtain ⟨r,C,m,⟨num,s⟩⟩ := dependentCover (X := fun w : T × DigestWords => Transcript(w.1))
    (fun w => All w.1 w.2) (fun w => Frames(w.1))
  let a := fun t => Occupancy.fullKeys C num (Messages t) (Devices t) (All t) Config
  let b := fun w : T × DigestWords => priorKeys Prefix(w.2) Post(w.2) Messages (fun x => Devices x w.2) w.1
  refine ⟨r,C,m,num,(fun t u => s (t,u)),(Finset.univ.biUnion a ∪ Finset.univ.biUnion b),?_,?_⟩
  · intro t x hx
    exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩))
  · intro u t x hx
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨(t,u),Finset.mem_univ _,hx⟩))

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
