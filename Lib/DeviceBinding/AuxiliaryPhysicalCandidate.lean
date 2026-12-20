-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryEnrolledBound
import DeviceBinding.ShakeForkRegisteredPass

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- The guarded target, candidate, original logical signing log and final
physical signing log. The candidate is the very search used by the late-game
replay client. Auxiliary candidate responses never enter this function. -/
noncomputable def physicalCandidate (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (Q : P256Point) (r : PhysicalReport Obs Obs) : LateObservation :=
  let a := r.1.1.1
  let b := r.1.2.1
  let accepted := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce r.1.1
  let target := if accepted then some (signingTarget v.device a.output) else none
  let candidate := if accepted then (ShakeFork.registeredSearch (profile := profile) pg v valid Q a b).1 else none
  (⟨target,candidate,r.1.1.2,r.2⟩,a.inner)

theorem physicalCandidate_originalWin (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (secret : P256Scalar) (r : PhysicalReport Obs Obs)
    (accepted : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce r.1.1 = true)
    (sig : Signing.Signature P256Scalar)
    (returned : (ShakeFork.registeredSearch (profile := profile) pg v valid (secret • p256Generator) r.1.1.1 r.1.2.1).1 = some sig)
    (verified : SMBitForkCandidateValid p256_order_annihilates (secret • p256Generator)
      (signingTarget v.device r.1.1.1.output).presentedK (InnerDigestSigning.p256Representative r.1.1.1.inner) sig) :
    observedOriginalWin secret (physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce (secret • p256Generator) r) := by
  have fresh := (registeredScore_implies_deviceSocket (profile := profile) pg GT HT v valid k schemaWidth nonce
    r.1.1.1 r.1.1.2 accepted).2
  unfold observedOriginalWin Signing.LateOriginalWin physicalCandidate
  simp only [accepted,ite_true,returned,Option.some.injEq]
  exact ⟨_,_,rfl,rfl,fresh,verified.2,verified.1⟩

/-- Push the whole candidate and its two logs through the family-to-physical
law for the actual sampled original and replacement SHAKE words. On a
rejected original the pair experiment still runs its second pass; the target
and candidate are then absent. -/
theorem physicalCandidate_law (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v)
    (log : SigningLog) (T U : Nat) :
    let Q := secret • p256Generator
    let pass := observePublicPass (profile := profile) pg v parsed wallet
    let report := physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q
    (fun z : SearchRecord Obs limbs cfg.reps T U => report (z.2.1.1 z.2.1.2)) <$>
        registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U =ᵈ
      (do let x ← $ᵗ Sample
          let wr ← publicPairReport limbs cfg.reps outside secret (joinedShake outsideShake x.1) pass
            (registeredChoice outsideShake x pass) log
          pure (report wr.2)) := by
  intro Q pass report
  unfold registeredSearch
  simp only [map_bind,map_pure]
  apply _root_.EvalDistEq.bind_right
  intro x
  have eq := (trial_physical_law limbs cfg.reps outside secret (joinedShake outsideShake x.1)
    pass (registeredChoice outsideShake x pass) log T U).map (fun wr => report wr.2)
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] using eq

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
