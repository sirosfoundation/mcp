-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DomainSetupBudgetTape
import DeviceBinding.ProvisionedEnrollmentRecovery

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem decide_same {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · simp [hp,h.mp hp]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp,hq]

private theorem replayDraw_order {G B X Y Z : Type} [SampleableType X] [SampleableType Y] [SampleableType Z]
    {limbs reps : Nat} (draw : X → ProbComp G) (use : X → Y → Z → SeedTable → World limbs reps → G → ProbComp B) :
    (do let s ← $ᵗ SeedTable
        let x ← $ᵗ X
        let g ← draw x
        let w ← $ᵗ World limbs reps
        let y ← $ᵗ Y
        let z ← $ᵗ Z
        use x y z s w g) =ᵈ
      (do let c ← $ᵗ (X × Y × Z)
          let sw ← $ᵗ (SeedTable × World limbs reps)
          let g ← draw c.1
          use c.1 c.2.1 c.2.2 sw.1 sw.2 g) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [SampleableType.uniformSample_prod_eq_bind X (Y × Z),bind_assoc,pure_bind]
  apply _root_.EvalDistEq.bind_right
  intro x
  refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ SeedTable) (draw x) _).trans ?_
  let rest := fun (yz : Y × Z) (sw : SeedTable × World limbs reps) g => use x yz.1 yz.2 sw.1 sw.2 g
  have lhs : (do let g ← draw x
                 let s ← $ᵗ SeedTable
                 let w ← $ᵗ World limbs reps
                 let y ← $ᵗ Y
                 let z ← $ᵗ Z
                 use x y z s w g) =
      (do let g ← draw x
          let sw ← $ᵗ (SeedTable × World limbs reps)
          let yz ← $ᵗ (Y × Z)
          rest yz sw g) := by simp only [rest,SampleableType.uniformSample_prod_eq_bind,bind_assoc,pure_bind]
  rw [lhs]
  refine (_root_.EvalDistEq.bind_right (draw x) fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap (draw x) ($ᵗ (Y × Z)) _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro yz
  exact OracleComp.EvalDistEq.bind_bind_swap (draw x) ($ᵗ (SeedTable × World limbs reps)) _

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Bound the exact public-hash alternatives of the retained pre-nonce
enrollment when the issuer is provisioned from the same public table. Three
XMD setup reads are charged once in each chronological collision trial. -/
theorem provisioned_routed_hashBad_le [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (indexFits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      adv (($ᵗ (↥keys → BindingDigest)) >>= fun t =>
        let outside := bbsOutsideBytes t
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
          schemaWidth outside secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad) ≤
      ((2 + limbs*(T+1)*2 + (Fintype.card (PARoles profile)+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
        ((((4*cost+8) * ((4*cost+8)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
      V * ((((4*cost+6) * ((4*cost+6)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  intro cost
  let Q := secret • p256Generator
  let Stage (d : Nat) := (issuers d).K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let keyed (d : Nat) : ProbComp (Stage d) := do
    let k ← (issuers d).keyGen
    let z ← preNonceDraw (issuers d) k Q signedIndex issuedLimbs (pre d)
    pure (k,z)
  let pass (d : Nat) (z : Stage d) := observePublicPass (profile := profile) pg (verify d z.2.2)
    (parsed d z.2.2) (wallet z.2.1.1 z.2.2 Q)
  have spent (d : Nat) (z : Stage d) : PFunctor.FreeM.IsChargeBound (pass d z) clientShaCharge cost :=
    (budget _ _).bind fun o => registeredObserve_sha_charge (profile := profile) pg (verify d z.2.2) (parsed d z.2.2) o
  let pair (d : Nat) (z : Stage d) (x : Sample) :=
    physicalReportClient (pass d z) (registeredChoice outsideShake x (pass d z))
  have both (d : Nat) (z : Stage d) (x : Sample) :
      PFunctor.FreeM.IsChargeBound (pair d z x) clientShaCharge (cost+cost) :=
    physicalReportClient_shaBudget _ _ cost cost (spent d z) (fun _ => spent d z)
  choose privateDraw privateBudget privateLaw using fun d (z : Stage d) x =>
    jointOutputs_independent_client (limbs := limbs) (reps := cfg.reps)
      secret (joinedShake outsideShake x.1) (pair d z x) [] (both d z x)
  let Carrier := Nonce × (Obs × SigningLog → Bool) × OracleComp RawSHA (PhysicalReport Obs Obs)
  let pack (d : Nat) (z : Stage d) (client : OracleComp RawSHA (PhysicalReport Obs Obs)) : Carrier :=
    (z.2.2,registeredScore (profile := profile) pg (verify d z.2.2) GT HT valid z.1 schemaWidth (encodeNonce z.2.2),client)
  let afterSetup (x : Sample) (d : Nat) : ProbComp Carrier := do
    let z ← keyed d
    pack d z <$> privateDraw d z x
  have actualBudget (x : Sample) (d : Nat) (a : Carrier) (ha : a ∈ support (afterSetup x d)) :
      IsQueryBoundP a.2.2 (fun _ => True) (cost+cost) := by
    obtain ⟨z,_,hc⟩ := (mem_support_bind_iff _ _ _).mp ha
    rw [support_map] at hc
    obtain ⟨c,hm,rfl⟩ := hc
    exact privateBudget d z x c hm
  let Coins := Sample × SearchCoins cfg.reps T U × (Fin V → BindingDigest)
  let Public := SeedTable × World limbs cfg.reps
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let test (outside : ByteArray → BindingDigest) (d : Nat) (c : Coins) (sw : Public) (a : Carrier) :=
    let family := fun ws : World limbs cfg.reps × SeedTable => run a.2.2 (sha (bbsOutside outside ws.2) ws.1)
    decide (deviceSelectedBad pg (verify d a.1) fits (parsed d a.1) (scheduledRound profile) a.2.1
        outside sw.1 sw.2 family c.1 c.2.1 ∨
      BbsB0Collision pg (verify d a.1) outside a.2.1 family sw.2 sw.1 c.2.2)
  choose need good using fun c : Coins => selectedCollisions_after_setup pg (fun d (a : Carrier) => verify d a.1)
    fits indexFits (issuerDomainRead payload) (afterSetup c.1) (fun d a => parsed d a.1) (fun _ a => a.2.1)
    (scheduledRound profile) c.1 c.2.1 c.2.2 (fun a => a.2.2) 3 (cost+cost)
    (issuerDomainRead_budget payload) (actualBudget c.1)
  refine ⟨Finset.univ.biUnion need,fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let ext := ($ᵗ E)
  let domain (t : E) := bbsScalarView (toFieldWord (fixedExpand (bbsOutsideBytes t) payload issuerDomainTag))
  have slice (outside : ByteArray → BindingDigest) (d : Nat) (z : Stage d) :
      (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
        outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake wallet [] z.2.1.1 z.2.2 =ᵈ
      (do let c ← $ᵗ Coins
          let sw ← $ᵗ Public
          let a ← privateDraw d z c.1
          pure (test outside d c sw (pack d z a))) := by
    let detect (x : Sample) (xs : SearchCoins cfg.reps T U) (ys : Fin V → BindingDigest)
        (s : SeedTable) (w : World limbs cfg.reps) (G : World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :
        ProbComp Bool :=
      let record : BbsRecord Out limbs cfg.reps T U V := ((s,ys,G),(x,((fun u => G (u,s),w),xs)))
      pure (decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 record))
    let joint (x : Sample) : ProbComp (World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :=
      jointOutputs outside secret (joinedShake outsideShake x.1) (pair d z x) []
    have flatten : (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake wallet [] z.2.1.1 z.2.2 =
        (do let s ← $ᵗ SeedTable
            let x ← $ᵗ Sample
            let G ← joint x
            let w ← $ᵗ World limbs cfg.reps
            let xs ← $ᵗ SearchCoins cfg.reps T U
            let ys ← $ᵗ (Fin V → BindingDigest)
            detect x xs ys s w G) := by
      simp only [bbsCont,bbsSearch,map_bind,map_pure,joint,pair,pass,detect,Q]
    rw [flatten]
    refine (replayDraw_order (limbs := limbs) (reps := cfg.reps) joint detect).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    apply _root_.EvalDistEq.bind_right
    intro sw
    refine ((privateLaw d z c.1 outside).symm.bind_left (detect c.1 c.2.1 c.2.2 sw.1 sw.2)).trans ?_
    rw [bind_map_left]
    apply _root_.EvalDistEq.bind_right
    intro a
    have answer : detect c.1 c.2.1 c.2.2 sw.1 sw.2
        (fun ws => run a (sha (bbsOutside outside ws.2) ws.1)) = pure (test outside d c sw (pack d z a)) := by
      simp only [detect,test,pack]
      exact congrArg (pure : Bool → ProbComp Bool) (decide_same Iff.rfl)
    exact Eq.subst (motive := fun p : ProbComp Bool => p =ᵈ pure (test outside d c sw (pack d z a)))
      answer.symm EvalDistEq.rfl
  let combined (c : Coins) (t : E) (sw : Public) :=
    afterSetup c.1 (domain t) >>= fun a => pure (test (bbsOutsideBytes t) (domain t) c sw a)
  have law : (ext >>= fun t =>
      (routedRecoveryGamesAtExterior (profile := profile) pg (verify (domain t)) (parsed (domain t)) encodeNonce GT HT valid
        schemaWidth (bbsOutsideBytes t) secret outsideShake signedIndex issuedLimbs (pre (domain t)) wallet fallback T U V).hashBad) =ᵈ
      (do let c ← $ᵗ Coins
          let t ← ext
          let sw ← $ᵗ Public
          combined c t sw) := by
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap ext ($ᵗ Coins) (fun t c => ($ᵗ Public) >>= combined c t))
    apply _root_.EvalDistEq.bind_right
    intro t
    let d := domain t
    have chosen := _root_.EvalDistEq.bind_right (keyed d) (fun z => slice (bbsOutsideBytes t) d z)
    have start : (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
        schemaWidth (bbsOutsideBytes t) secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad =
        (keyed d >>= fun z => (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
          encodeNonce GT HT valid schemaWidth (bbsOutsideBytes t) z.1 z.2.2 r)) <$>
            bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d) (bbsOutsideBytes t)
              secret outsideShake wallet [] z.2.1.1 z.2.2) := by
      simp only [routedRecoveryGamesAtExterior,issuanceRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,keyed,Q]
    rw [show domain t = d from rfl, start]
    refine chosen.trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Coins) _).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    simpa only [combined,afterSetup,bind_assoc,bind_map_left] using
      OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Public)
        (fun z sw => privateDraw d z c.1 >>= fun a => pure (test (bbsOutsideBytes t) d c sw (pack d z a)))
  change adv (ext >>= _) ≤ _
  rw [adv,law.prEvent_eq]
  apply prEvent_bind_le_of_forall_le
  intro c
  let toWorld : (E × Public) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1),fun z => (z.2,z.1.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  let adaptive (z : BbsWorldDraw limbs cfg.reps keys) :=
    let d := run (issuerDomainRead payload) (bbsPublicFunction z)
    afterSetup c.1 d >>= fun a => pure (test (bbsOutsideBytes z.2) d c (z.1.2,z.1.1) a)
  have same (z : BbsWorldDraw limbs cfg.reps keys) :
      run (issuerDomainRead payload) (bbsPublicFunction z) = domain z.2 :=
    issuerDomainRead_replay indexFits payload (bbsOutsideBytes z.2) z.1.2 z.1.1
  have cell (t : E) (sw : Public) : adaptive (toWorld (t,sw)) = combined c t sw := by
    simp only [adaptive,same,combined,toWorld,Equiv.coe_fn_mk]
    cases sw
    rfl
  have stitch : (do let t ← ext; let sw ← $ᵗ Public; adaptive (toWorld (t,sw))) =
      (toWorld <$> ($ᵗ (E × Public))) >>= adaptive := by
    simp only [ext,bind_map_left,SampleableType.uniformSample_prod_eq_bind E Public,bind_assoc,pure_bind]
  have shuffled : (do let t ← ext; let sw ← $ᵗ Public; combined c t sw) =ᵈ
      (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>= adaptive) := by
    simp only [cell] at stitch
    rw [stitch]
    exact (SampleableType.map_uniformSample_evalDistEq_of_bijective toWorld.bijective).bind_left adaptive
  rw [shuffled.prEvent_eq]
  have bound := good c keys (searchFootprint_subset need c keys incl)
  rw [show 3 + 2*(cost+cost) + 5 = 4*cost+8 by omega, show 3 + 2*(cost+cost) + 3 = 4*cost+6 by omega] at bound
  simpa only [adaptive,test] using bound

/-- Specialize the collision bound to the legacy registered issuance policy. -/
theorem provisioned_enrolled_hashBad_le [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (indexFits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      adv (($ᵗ (↥keys → BindingDigest)) >>= fun t =>
        let outside := bbsOutsideBytes t
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (enrolledRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
          schemaWidth outside secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad) ≤
      ((2 + limbs*(T+1)*2 + (Fintype.card (PARoles profile)+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
        ((((4*cost+8) * ((4*cost+8)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
      V * ((((4*cost+6) * ((4*cost+6)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) :=
  provisioned_routed_hashBad_le (profile := profile) pg payload indexFits issuers verify parsed encodeNonce GT HT valid
    schemaWidth secret outsideShake signedIndex issuedLimbs pre wallet fallback qH T U V budget

/-- Bound the exact retained replay collision trials after a public setup and
with one registered exterior reply. The actual setup selects both the issuer
and the wallet, and is charged in every chronological comparison trial. -/
theorem routed_hashBad_after_setup_from_one [DecidableEq G1] [DecidableEq Tom]
    {D : Type} (setup : OracleComp RawSHA D) (extraSetup : Nat)
    (setupBudget : IsQueryBoundP setup (fun _ => True) (3+extraSetup))
    (indexFits : limbs*cfg.reps ≤ 65536)
    (replay : ∀ (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs cfg.reps),
      run setup (sha (bbsOutside outside s) w) = run setup outside)
    (issuers : D → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : D → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ d st n, PFunctor.FreeM.IsChargeBound (wallet d st n (secret • p256Generator)) clientShaCharge qH)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      adv (($ᵗ (↥keys → BindingDigest)) >>= fun t =>
        let outside := Function.update (bbsOutsideBytes t) seed digest
        let d := run setup outside
        (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
          schemaWidth outside secret outsideShake signedIndex issuedLimbs (pre d) (wallet d) fallback T U V).hashBad) ≤
      ((2 + limbs*(T+1)*2 + (Fintype.card (PARoles profile)+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
        ((((4*cost+8+extraSetup) * (4*cost+9+extraSetup) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
      V * ((((4*cost+6+extraSetup) * (4*cost+7+extraSetup) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  intro cost
  let Q := secret • p256Generator
  let Stage (d : D) := (issuers d).K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let keyed (d : D) : ProbComp (Stage d) := do
    let k ← (issuers d).keyGen
    let z ← preNonceDraw (issuers d) k Q signedIndex issuedLimbs (pre d)
    pure (k,z)
  let pass (d : D) (z : Stage d) := observePublicPass (profile := profile) pg (verify d z.2.2)
    (parsed d z.2.2) (wallet d z.2.1.1 z.2.2 Q)
  have spent (d : D) (z : Stage d) : PFunctor.FreeM.IsChargeBound (pass d z) clientShaCharge cost :=
    (budget _ _ _).bind fun o => registeredObserve_sha_charge (profile := profile) pg (verify d z.2.2) (parsed d z.2.2) o
  let pair (d : D) (z : Stage d) (x : Sample) :=
    physicalReportClient (pass d z) (registeredChoice outsideShake x (pass d z))
  have both (d : D) (z : Stage d) (x : Sample) :
      PFunctor.FreeM.IsChargeBound (pair d z x) clientShaCharge (cost+cost) :=
    physicalReportClient_shaBudget _ _ cost cost (spent d z) (fun _ => spent d z)
  choose privateDraw privateBudget privateLaw using fun d (z : Stage d) x =>
    jointOutputs_independent_client (limbs := limbs) (reps := cfg.reps)
      secret (joinedShake outsideShake x.1) (pair d z x) [] (both d z x)
  let Carrier := Nonce × (Obs × SigningLog → Bool) × OracleComp RawSHA (PhysicalReport Obs Obs)
  let pack (d : D) (z : Stage d) (client : OracleComp RawSHA (PhysicalReport Obs Obs)) : Carrier :=
    (z.2.2,registeredScore (profile := profile) pg (verify d z.2.2) GT HT valid z.1 schemaWidth (encodeNonce z.2.2),client)
  let afterSetup (x : Sample) (d : D) : ProbComp Carrier := do
    let z ← keyed d
    pack d z <$> privateDraw d z x
  have actualBudget (x : Sample) (d : D) (a : Carrier) (ha : a ∈ support (afterSetup x d)) :
      IsQueryBoundP a.2.2 (fun _ => True) (cost+cost) := by
    obtain ⟨z,_,hc⟩ := (mem_support_bind_iff _ _ _).mp ha
    rw [support_map] at hc
    obtain ⟨c,hm,rfl⟩ := hc
    exact privateBudget d z x c hm
  let Coins := Sample × SearchCoins cfg.reps T U × (Fin V → BindingDigest)
  let Public := SeedTable × World limbs cfg.reps
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let test (outside : ByteArray → BindingDigest) (d : D) (c : Coins) (sw : Public) (a : Carrier) :=
    let family := fun ws : World limbs cfg.reps × SeedTable => run a.2.2 (sha (bbsOutside outside ws.2) ws.1)
    decide (deviceSelectedBad pg (verify d a.1) fits (parsed d a.1) (scheduledRound profile) a.2.1
        outside sw.1 sw.2 family c.1 c.2.1 ∨
      BbsB0Collision pg (verify d a.1) outside a.2.1 family sw.2 sw.1 c.2.2)
  choose need good using fun c : Coins => selectedCollisions_after_setup_from_one pg (fun d (a : Carrier) => verify d a.1)
    fits indexFits setup (afterSetup c.1) (fun d a => parsed d a.1) (fun _ a => a.2.1)
    (scheduledRound profile) c.1 c.2.1 c.2.2 (fun a => a.2.2) (3+extraSetup) (cost+cost)
    setupBudget (actualBudget c.1) seed digest outsideBbs outsideDevice
  refine ⟨Finset.univ.biUnion need,fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let ext := ($ᵗ E)
  let domain (t : E) := run setup (Function.update (bbsOutsideBytes t) seed digest)
  have slice (outside : ByteArray → BindingDigest) (d : D) (z : Stage d) :
      (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
        outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake (wallet d) [] z.2.1.1 z.2.2 =ᵈ
      (do let c ← $ᵗ Coins
          let sw ← $ᵗ Public
          let a ← privateDraw d z c.1
          pure (test outside d c sw (pack d z a))) := by
    let detect (x : Sample) (xs : SearchCoins cfg.reps T U) (ys : Fin V → BindingDigest)
        (s : SeedTable) (w : World limbs cfg.reps) (G : World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :
        ProbComp Bool :=
      let record : BbsRecord Out limbs cfg.reps T U V := ((s,ys,G),(x,((fun u => G (u,s),w),xs)))
      pure (decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 record))
    let joint (x : Sample) : ProbComp (World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :=
      jointOutputs outside secret (joinedShake outsideShake x.1) (pair d z x) []
    have flatten : (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake (wallet d) [] z.2.1.1 z.2.2 =
        (do let s ← $ᵗ SeedTable
            let x ← $ᵗ Sample
            let G ← joint x
            let w ← $ᵗ World limbs cfg.reps
            let xs ← $ᵗ SearchCoins cfg.reps T U
            let ys ← $ᵗ (Fin V → BindingDigest)
            detect x xs ys s w G) := by
      simp only [bbsCont,bbsSearch,map_bind,map_pure,joint,pair,pass,detect,Q]
    rw [flatten]
    refine (replayDraw_order (limbs := limbs) (reps := cfg.reps) joint detect).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    apply _root_.EvalDistEq.bind_right
    intro sw
    refine ((privateLaw d z c.1 outside).symm.bind_left (detect c.1 c.2.1 c.2.2 sw.1 sw.2)).trans ?_
    rw [bind_map_left]
    apply _root_.EvalDistEq.bind_right
    intro a
    have answer : detect c.1 c.2.1 c.2.2 sw.1 sw.2
        (fun ws => run a (sha (bbsOutside outside ws.2) ws.1)) = pure (test outside d c sw (pack d z a)) := by
      simp only [detect,test,pack]
      exact congrArg (pure : Bool → ProbComp Bool) (decide_same Iff.rfl)
    exact Eq.subst (motive := fun p : ProbComp Bool => p =ᵈ pure (test outside d c sw (pack d z a)))
      answer.symm EvalDistEq.rfl
  let combined (c : Coins) (t : E) (sw : Public) :=
    afterSetup c.1 (domain t) >>= fun a => pure (test (Function.update (bbsOutsideBytes t) seed digest) (domain t) c sw a)
  have law : (ext >>= fun t =>
      (routedRecoveryGamesAtExterior (profile := profile) pg (verify (domain t)) (parsed (domain t)) encodeNonce GT HT valid
        schemaWidth (Function.update (bbsOutsideBytes t) seed digest) secret outsideShake signedIndex issuedLimbs (pre (domain t)) (wallet (domain t)) fallback T U V).hashBad) =ᵈ
      (do let c ← $ᵗ Coins
          let t ← ext
          let sw ← $ᵗ Public
          combined c t sw) := by
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap ext ($ᵗ Coins) (fun t c => ($ᵗ Public) >>= combined c t))
    apply _root_.EvalDistEq.bind_right
    intro t
    let d := domain t
    have chosen := _root_.EvalDistEq.bind_right (keyed d) (fun z => slice (Function.update (bbsOutsideBytes t) seed digest) d z)
    have start : (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
        schemaWidth (Function.update (bbsOutsideBytes t) seed digest) secret outsideShake signedIndex issuedLimbs (pre d) (wallet d) fallback T U V).hashBad =
        (keyed d >>= fun z => (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
          encodeNonce GT HT valid schemaWidth (Function.update (bbsOutsideBytes t) seed digest) z.1 z.2.2 r)) <$>
            bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d) (Function.update (bbsOutsideBytes t) seed digest)
              secret outsideShake (wallet d) [] z.2.1.1 z.2.2) := by
      simp only [routedRecoveryGamesAtExterior,issuanceRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,keyed,Q]
    rw [show domain t = d from rfl, start]
    refine chosen.trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Coins) _).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    simpa only [combined,afterSetup,bind_assoc,bind_map_left] using
      OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Public)
        (fun z sw => privateDraw d z c.1 >>= fun a => pure (test (Function.update (bbsOutsideBytes t) seed digest) d c sw (pack d z a)))
  change adv (ext >>= _) ≤ _
  rw [adv,law.prEvent_eq]
  apply prEvent_bind_le_of_forall_le
  intro c
  let toWorld : (E × Public) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1),fun z => (z.2,z.1.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  let adaptive (z : BbsWorldDraw limbs cfg.reps keys) :=
    let d := run setup (Function.update (bbsPublicFunction z) seed digest)
    afterSetup c.1 d >>= fun a => pure (test (Function.update (bbsOutsideBytes z.2) seed digest) d c (z.1.2,z.1.1) a)
  have same (z : BbsWorldDraw limbs cfg.reps keys) :
      run setup (Function.update (bbsPublicFunction z) seed digest) = domain z.2 :=
    calc
      _ = run setup
          (sha (bbsOutside (Function.update (bbsOutsideBytes z.2) seed digest) z.1.2) z.1.1) := by
        rw [schemaCell_replayOutside indexFits _ _ _ seed digest outsideBbs outsideDevice]
        rfl
      _ = _ := replay (Function.update (bbsOutsideBytes z.2) seed digest) z.1.2 z.1.1
  have cell (t : E) (sw : Public) : adaptive (toWorld (t,sw)) = combined c t sw := by
    simp only [adaptive,same,combined,toWorld,Equiv.coe_fn_mk]
    cases sw
    rfl
  have stitch : (do let t ← ext; let sw ← $ᵗ Public; adaptive (toWorld (t,sw))) =
      (toWorld <$> ($ᵗ (E × Public))) >>= adaptive := by
    simp only [ext,bind_map_left,SampleableType.uniformSample_prod_eq_bind E Public,bind_assoc,pure_bind]
  have shuffled : (do let t ← ext; let sw ← $ᵗ Public; combined c t sw) =ᵈ
      (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>= adaptive) := by
    simp only [cell] at stitch
    rw [stitch]
    exact (SampleableType.map_uniformSample_evalDistEq_of_bijective toWorld.bijective).bind_left adaptive
  rw [shuffled.prEvent_eq]
  have bound := good c keys (searchFootprint_subset need c keys incl)
  rw [show (3+extraSetup) + 2*(cost+cost) + 5 = 4*cost+8+extraSetup by omega, show (3+extraSetup) + 2*(cost+cost) + 3 = 4*cost+6+extraSetup by omega,
    show (3+extraSetup) + 2*(cost+cost) + 6 = 4*cost+9+extraSetup by omega, show (3+extraSetup) + 2*(cost+cost) + 4 = 4*cost+7+extraSetup by omega] at bound
  simpa only [adaptive,test] using bound

/-- Bound the exact retained replay collision trials with one registered SHA
reply and the three genuine issuer-domain setup queries in each trial. -/
theorem provisioned_routed_hashBad_le_from_one [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (indexFits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      adv (($ᵗ (↥keys → BindingDigest)) >>= fun t =>
        let outside := Function.update (bbsOutsideBytes t) seed digest
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
          schemaWidth outside secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad) ≤
      ((2 + limbs*(T+1)*2 + (Fintype.card (PARoles profile)+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
        ((((4*cost+8) * (4*cost+9) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
      V * ((((4*cost+6) * (4*cost+7) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  intro cost
  let Q := secret • p256Generator
  let Stage (d : Nat) := (issuers d).K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let keyed (d : Nat) : ProbComp (Stage d) := do
    let k ← (issuers d).keyGen
    let z ← preNonceDraw (issuers d) k Q signedIndex issuedLimbs (pre d)
    pure (k,z)
  let pass (d : Nat) (z : Stage d) := observePublicPass (profile := profile) pg (verify d z.2.2)
    (parsed d z.2.2) (wallet z.2.1.1 z.2.2 Q)
  have spent (d : Nat) (z : Stage d) : PFunctor.FreeM.IsChargeBound (pass d z) clientShaCharge cost :=
    (budget _ _).bind fun o => registeredObserve_sha_charge (profile := profile) pg (verify d z.2.2) (parsed d z.2.2) o
  let pair (d : Nat) (z : Stage d) (x : Sample) :=
    physicalReportClient (pass d z) (registeredChoice outsideShake x (pass d z))
  have both (d : Nat) (z : Stage d) (x : Sample) :
      PFunctor.FreeM.IsChargeBound (pair d z x) clientShaCharge (cost+cost) :=
    physicalReportClient_shaBudget _ _ cost cost (spent d z) (fun _ => spent d z)
  choose privateDraw privateBudget privateLaw using fun d (z : Stage d) x =>
    jointOutputs_independent_client (limbs := limbs) (reps := cfg.reps)
      secret (joinedShake outsideShake x.1) (pair d z x) [] (both d z x)
  let Carrier := Nonce × (Obs × SigningLog → Bool) × OracleComp RawSHA (PhysicalReport Obs Obs)
  let pack (d : Nat) (z : Stage d) (client : OracleComp RawSHA (PhysicalReport Obs Obs)) : Carrier :=
    (z.2.2,registeredScore (profile := profile) pg (verify d z.2.2) GT HT valid z.1 schemaWidth (encodeNonce z.2.2),client)
  let afterSetup (x : Sample) (d : Nat) : ProbComp Carrier := do
    let z ← keyed d
    pack d z <$> privateDraw d z x
  have actualBudget (x : Sample) (d : Nat) (a : Carrier) (ha : a ∈ support (afterSetup x d)) :
      IsQueryBoundP a.2.2 (fun _ => True) (cost+cost) := by
    obtain ⟨z,_,hc⟩ := (mem_support_bind_iff _ _ _).mp ha
    rw [support_map] at hc
    obtain ⟨c,hm,rfl⟩ := hc
    exact privateBudget d z x c hm
  let Coins := Sample × SearchCoins cfg.reps T U × (Fin V → BindingDigest)
  let Public := SeedTable × World limbs cfg.reps
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let test (outside : ByteArray → BindingDigest) (d : Nat) (c : Coins) (sw : Public) (a : Carrier) :=
    let family := fun ws : World limbs cfg.reps × SeedTable => run a.2.2 (sha (bbsOutside outside ws.2) ws.1)
    decide (deviceSelectedBad pg (verify d a.1) fits (parsed d a.1) (scheduledRound profile) a.2.1
        outside sw.1 sw.2 family c.1 c.2.1 ∨
      BbsB0Collision pg (verify d a.1) outside a.2.1 family sw.2 sw.1 c.2.2)
  choose need good using fun c : Coins => selectedCollisions_after_setup_from_one pg (fun d (a : Carrier) => verify d a.1)
    fits indexFits (issuerDomainRead payload) (afterSetup c.1) (fun d a => parsed d a.1) (fun _ a => a.2.1)
    (scheduledRound profile) c.1 c.2.1 c.2.2 (fun a => a.2.2) 3 (cost+cost)
    (issuerDomainRead_budget payload) (actualBudget c.1) seed digest outsideBbs outsideDevice
  refine ⟨Finset.univ.biUnion need,fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let ext := ($ᵗ E)
  let domain (t : E) := bbsScalarView (toFieldWord (fixedExpand (Function.update (bbsOutsideBytes t) seed digest) payload issuerDomainTag))
  have slice (outside : ByteArray → BindingDigest) (d : Nat) (z : Stage d) :
      (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
        outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake wallet [] z.2.1.1 z.2.2 =ᵈ
      (do let c ← $ᵗ Coins
          let sw ← $ᵗ Public
          let a ← privateDraw d z c.1
          pure (test outside d c sw (pack d z a))) := by
    let detect (x : Sample) (xs : SearchCoins cfg.reps T U) (ys : Fin V → BindingDigest)
        (s : SeedTable) (w : World limbs cfg.reps) (G : World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :
        ProbComp Bool :=
      let record : BbsRecord Out limbs cfg.reps T U V := ((s,ys,G),(x,((fun u => G (u,s),w),xs)))
      pure (decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 record))
    let joint (x : Sample) : ProbComp (World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs) :=
      jointOutputs outside secret (joinedShake outsideShake x.1) (pair d z x) []
    have flatten : (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
        encodeNonce GT HT valid schemaWidth outside z.1 z.2.2 r)) <$>
        bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d)
          outside secret outsideShake wallet [] z.2.1.1 z.2.2 =
        (do let s ← $ᵗ SeedTable
            let x ← $ᵗ Sample
            let G ← joint x
            let w ← $ᵗ World limbs cfg.reps
            let xs ← $ᵗ SearchCoins cfg.reps T U
            let ys ← $ᵗ (Fin V → BindingDigest)
            detect x xs ys s w G) := by
      simp only [bbsCont,bbsSearch,map_bind,map_pure,joint,pair,pass,detect,Q]
    rw [flatten]
    refine (replayDraw_order (limbs := limbs) (reps := cfg.reps) joint detect).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    apply _root_.EvalDistEq.bind_right
    intro sw
    refine ((privateLaw d z c.1 outside).symm.bind_left (detect c.1 c.2.1 c.2.2 sw.1 sw.2)).trans ?_
    rw [bind_map_left]
    apply _root_.EvalDistEq.bind_right
    intro a
    have answer : detect c.1 c.2.1 c.2.2 sw.1 sw.2
        (fun ws => run a (sha (bbsOutside outside ws.2) ws.1)) = pure (test outside d c sw (pack d z a)) := by
      simp only [detect,test,pack]
      exact congrArg (pure : Bool → ProbComp Bool) (decide_same Iff.rfl)
    exact Eq.subst (motive := fun p : ProbComp Bool => p =ᵈ pure (test outside d c sw (pack d z a)))
      answer.symm EvalDistEq.rfl
  let combined (c : Coins) (t : E) (sw : Public) :=
    afterSetup c.1 (domain t) >>= fun a => pure (test (Function.update (bbsOutsideBytes t) seed digest) (domain t) c sw a)
  have law : (ext >>= fun t =>
      (routedRecoveryGamesAtExterior (profile := profile) pg (verify (domain t)) (parsed (domain t)) encodeNonce GT HT valid
        schemaWidth (Function.update (bbsOutsideBytes t) seed digest) secret outsideShake signedIndex issuedLimbs (pre (domain t)) wallet fallback T U V).hashBad) =ᵈ
      (do let c ← $ᵗ Coins
          let t ← ext
          let sw ← $ᵗ Public
          combined c t sw) := by
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap ext ($ᵗ Coins) (fun t c => ($ᵗ Public) >>= combined c t))
    apply _root_.EvalDistEq.bind_right
    intro t
    let d := domain t
    have chosen := _root_.EvalDistEq.bind_right (keyed d) (fun z => slice (Function.update (bbsOutsideBytes t) seed digest) d z)
    have start : (routedRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
        schemaWidth (Function.update (bbsOutsideBytes t) seed digest) secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad =
        (keyed d >>= fun z => (fun r => decide (bbsHashBadAt (profile := profile) pg (verify d) (parsed d)
          encodeNonce GT HT valid schemaWidth (Function.update (bbsOutsideBytes t) seed digest) z.1 z.2.2 r)) <$>
            bbsCont (profile := profile) (T := T) (U := U) (V := V) pg (verify d) (parsed d) (Function.update (bbsOutsideBytes t) seed digest)
              secret outsideShake wallet [] z.2.1.1 z.2.2) := by
      simp only [routedRecoveryGamesAtExterior,issuanceRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,keyed,Q]
    rw [show domain t = d from rfl, start]
    refine chosen.trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Coins) _).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro c
    simpa only [combined,afterSetup,bind_assoc,bind_map_left] using
      OracleComp.EvalDistEq.bind_bind_swap (keyed d) ($ᵗ Public)
        (fun z sw => privateDraw d z c.1 >>= fun a => pure (test (Function.update (bbsOutsideBytes t) seed digest) d c sw (pack d z a)))
  change adv (ext >>= _) ≤ _
  rw [adv,law.prEvent_eq]
  apply prEvent_bind_le_of_forall_le
  intro c
  let toWorld : (E × Public) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1),fun z => (z.2,z.1.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  let adaptive (z : BbsWorldDraw limbs cfg.reps keys) :=
    let d := run (issuerDomainRead payload) (Function.update (bbsPublicFunction z) seed digest)
    afterSetup c.1 d >>= fun a => pure (test (Function.update (bbsOutsideBytes z.2) seed digest) d c (z.1.2,z.1.1) a)
  have same (z : BbsWorldDraw limbs cfg.reps keys) :
      run (issuerDomainRead payload) (Function.update (bbsPublicFunction z) seed digest) = domain z.2 :=
    calc
      _ = run (issuerDomainRead payload)
          (sha (bbsOutside (Function.update (bbsOutsideBytes z.2) seed digest) z.1.2) z.1.1) := by
        rw [schemaCell_replayOutside indexFits _ _ _ seed digest outsideBbs outsideDevice]
        rfl
      _ = _ := issuerDomainRead_replay indexFits payload
        (Function.update (bbsOutsideBytes z.2) seed digest) z.1.2 z.1.1
  have cell (t : E) (sw : Public) : adaptive (toWorld (t,sw)) = combined c t sw := by
    simp only [adaptive,same,combined,toWorld,Equiv.coe_fn_mk]
    cases sw
    rfl
  have stitch : (do let t ← ext; let sw ← $ᵗ Public; adaptive (toWorld (t,sw))) =
      (toWorld <$> ($ᵗ (E × Public))) >>= adaptive := by
    simp only [ext,bind_map_left,SampleableType.uniformSample_prod_eq_bind E Public,bind_assoc,pure_bind]
  have shuffled : (do let t ← ext; let sw ← $ᵗ Public; combined c t sw) =ᵈ
      (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>= adaptive) := by
    simp only [cell] at stitch
    rw [stitch]
    exact (SampleableType.map_uniformSample_evalDistEq_of_bijective toWorld.bijective).bind_left adaptive
  rw [shuffled.prEvent_eq]
  have bound := good c keys (searchFootprint_subset need c keys incl)
  rw [show 3 + 2*(cost+cost) + 5 = 4*cost+8 by omega, show 3 + 2*(cost+cost) + 3 = 4*cost+6 by omega,
    show 3 + 2*(cost+cost) + 6 = 4*cost+9 by omega, show 3 + 2*(cost+cost) + 4 = 4*cost+7 by omega] at bound
  simpa only [adaptive,test] using bound

/-- Specialize the collision bound to the legacy registered issuance policy. -/
theorem provisioned_enrolled_hashBad_le_from_one [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (indexFits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      adv (($ᵗ (↥keys → BindingDigest)) >>= fun t =>
        let outside := Function.update (bbsOutsideBytes t) seed digest
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (enrolledRecoveryGamesAtExterior (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid
          schemaWidth outside secret outsideShake signedIndex issuedLimbs (pre d) wallet fallback T U V).hashBad) ≤
      ((2 + limbs*(T+1)*2 + (Fintype.card (PARoles profile)+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
        ((((4*cost+8) * (4*cost+9) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
      V * ((((4*cost+6) * (4*cost+7) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) :=
  provisioned_routed_hashBad_le_from_one (profile := profile) pg payload indexFits issuers verify parsed encodeNonce GT HT valid
    schemaWidth secret outsideShake signedIndex issuedLimbs pre wallet fallback qH T U V budget seed digest outsideBbs outsideDevice

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
