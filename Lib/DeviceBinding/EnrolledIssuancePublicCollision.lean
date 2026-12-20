-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceSearchPublicCollision
import DeviceBinding.AuxiliaryPreNonceComposition

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The two collision alternatives in the kept event, on its retained record and issuer key. -/
def bbsHashBadAt {T U V : Nat} (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (encodeNonce : Nonce → ByteArray) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (k : I.K) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : Prop :=
  let v := verifier n
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let table := bbsOutside outside r.1.1
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let views := selectedViews fits table (scheduledRound profile) score (·.binding) r.2
  selectedCollision pg v (scheduledRound profile) (sha table r.2.2.1.2) (parsed n) views ∨
    BbsB0Collision pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1

/-- One public SHA table suffices across every reachable outcome of the actual pre-nonce issuance
phase. The phase may choose the wallet state adaptively using the issuer's signing oracle. -/
theorem enrolledIssuance_public_collisions_le
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      Pr{let z ← (do
        let ext ← $ᵗ (↥keys → BindingDigest)
        let r ← issuanceRun (I := I) (secret • p256Generator) signedIndex issuedLimbs pre
          (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed (bbsOutsideBytes ext)
            secret outsideShake wallet log)
        pure (ext,r))}[
          bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
            (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2] ≤
        deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
          V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  intro cost
  let Q := secret • p256Generator
  let Z := I.K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let keyed : ProbComp Z := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q signedIndex issuedLimbs pre
    pure (k,z)
  have spent (st : State) (n : Nonce) : PFunctor.FreeM.IsChargeBound
      (observePublicPass (profile := profile) pg (verifier n) (parsed n) (wallet st n Q)) clientShaCharge cost :=
    (budget st n).bind fun o => registeredObserve_sha_charge (profile := profile) pg (verifier n) (parsed n) o
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  choose need good using fun z : Z => enrolledSearch_public_collisions_le (profile := profile)
    pg (verifier z.2.2) fits indexFits (scheduledRound profile) secret outsideShake (parsed z.2.2)
      (wallet z.2.1.1 z.2.2 Q) log cost (spent z.2.1.1 z.2.2) T U
  let states := (finite_private_support keyed).toFinset
  refine ⟨states.biUnion need, fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let Bad := fun (ext : E) (z : Z) (r : BbsRecord Out limbs cfg.reps T U V) =>
    bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      (bbsOutsideBytes ext) z.1 z.2.2 r
  let run := fun (ext : E) (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V)
    pg verifier parsed (bbsOutsideBytes ext) secret outsideShake wallet log z.2.1.1 z.2.2
  let test := fun (ext : E) (z : Z) => (fun r => decide (Bad ext z r)) <$> run ext z
  have swap := (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ E) keyed test).prEvent_eq (· = true)
  have original :
      Pr{let b ← ($ᵗ E >>= fun ext => keyed >>= test ext)}[b = true] =
      Pr{let z ← (do
        let ext ← $ᵗ E
        let r ← issuanceRun (I := I) Q signedIndex issuedLimbs pre
          (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed (bbsOutsideBytes ext)
            secret outsideShake wallet log)
        pure (ext,r))}[bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2] := by
    let aggregate := (do
      let ext ← $ᵗ E
      let r ← issuanceRun (I := I) Q signedIndex issuedLimbs pre
        (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed (bbsOutsideBytes ext)
          secret outsideShake wallet log)
      pure (ext,r))
    let check := fun z : E × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
      decide (Bad z.1 (z.2.1,z.2.2.1) z.2.2.2)
    have mapped : check <$> aggregate = (($ᵗ E) >>= fun ext => keyed >>= test ext) := by
      simp only [aggregate,check,keyed,test,run,issuanceRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
    rw [← mapped,prEvent_map]
    simp only [check, Bad,aggregate,decide_eq_true_eq]
  rw [← original,swap]
  apply prEvent_bind_le_of_forall_le_of_support
  intro z hz
  have slice : need z ⊆ keys := by
    intro x hx
    apply incl
    exact Finset.mem_biUnion.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz, hx⟩
  have h := good z keys slice
    (registeredScore (profile := profile) pg (verifier z.2.2) GT HT valid z.1 schemaWidth (encodeNonce z.2.2)) V
  let sliceRun := (do let ext ← $ᵗ E
                      let r ← run ext z
                      pure (ext,r))
  let detect := fun p : E × BbsRecord Out limbs cfg.reps T U V => decide (Bad p.1 z p.2)
  have project : detect <$> sliceRun = (($ᵗ E) >>= fun ext => test ext z) := by
    simp only [detect,sliceRun,test,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rw [← project,prEvent_map]
  simp only [detect,decide_eq_true_eq]
  simpa only [sliceRun,run,bbsCont,Bad,bbsHashBadAt,Q,E] using h

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
