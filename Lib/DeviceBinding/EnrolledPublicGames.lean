-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredRecoveryGames

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem average_three_games {A : Type} (draw : ProbComp A) (f g h j : A → ProbComp Bool)
    (loss : ℝ≥0∞) (bound : ∀ a, adv (f a) ≤ (adv (g a) + loss) + (adv (h a) + adv (j a))) :
    adv (draw >>= f) ≤ (adv (draw >>= g) + loss) + (adv (draw >>= h) + adv (draw >>= j)) := by
  let : MeasurableSpace A := ⊤
  simp only [adv,prEvent_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ a, ((adv (g a) + loss) + (adv (h a) + adv (j a))) ∂evalDist draw := lintegral_mono bound
       _ = ((∫⁻ a, adv (g a) ∂evalDist draw) + loss * evalDist draw Set.univ) +
         ((∫⁻ a, adv (h a) ∂evalDist draw) + ∫⁻ a, adv (j a) ∂evalDist draw) := by
           simp only [lintegral_add_right _ Measurable.of_discrete,lintegral_const]
       _ ≤ _ := by
         exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw))) le_rfl

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

abbrev IssuedSearchState (E K State Nonce : Type) (L : Nat) :=
  E × K × ((State × List (Fin L → BLSScalar)) × Nonce)

/-- Shared draw for the public SHA function, the issuer, the issuance transcript and the fresh nonce. -/
noncomputable def publicIssuedState [SampleableType Nonce] (keys : Finset ByteArray) (Q : P256Point)
    (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State) :
    ProbComp (IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L) := do
  let ext ← $ᵗ (↥keys → BindingDigest)
  let k ← I.keyGen
  let z ← preNonceDraw I k Q signedIndex issuedLimbs pre
  pure (ext,k,z)

/-- The registered bound under the joint table, key, issuance and nonce draw. The same setup supplies
each game, so correlated issuer and wallet state never change which enrolled key is being tested. -/
theorem enrolled_recovery_games [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (keys : Finset ByteArray) (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (s T U V : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := I) keys Q signedIndex issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
      (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
      z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
      (wallet z.2.2.1.1 z.2.2.2) secret fallback
    let completeRun := (do let ext ← $ᵗ (↥keys → BindingDigest)
                           let r ← issuanceRun (I := I) Q signedIndex issuedLimbs pre
                             (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
                               (bbsOutsideBytes ext) secret outsideShake wallet [])
                           pure (ext,r))
    Pr{let z ← completeRun}[bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2 ∧
        bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2] ≤
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) := by
  classical
  intro Q Z setup run coeffs strong completeRun
  let test := fun (z : Z) (r : BbsRecord Out limbs cfg.reps T U V) => decide
    (bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth (bbsOutsideBytes z.1) z.2.1 z.2.2.2 r ∧
     bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2 r)
  let select := fun z => test z <$> run z
  let tom := fun z => relExp [GT,HT] ((fun r => (coeffs z r).1) <$> run z)
  let bls := fun z => relExp [pg.Y0,pg.Y1] ((fun r => (coeffs z r).2) <$> run z)
  let check := fun z : (↥keys → BindingDigest) × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    test (z.1,z.2.1,z.2.2.1) z.2.2.2
  have original : check <$> completeRun = (setup >>= select) := by
    simp only [check,setup,select,run,completeRun,publicIssuedState,issuanceRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  have bound := average_three_games setup select strong tom bls (s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) (by
    intro z
    have h := kept_recovery_le_games (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret nonzero outsideShake z.2.1 z.2.2.2 (wallet z.2.2.1.1 z.2.2.2) fallback
      s T U V (budget _ _) (framed _ _)
    simp only [select,adv,prEvent_map,test,decide_eq_true_eq]
    simpa only [run,tom,bls,coeffs,strong,bbsCont,adv] using h)
  rw [← original] at bound
  simpa only [adv,prEvent_map,check,test,decide_eq_true_eq,tom,bls,relExp,bind_assoc] using bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
