-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryEnrolledBound
import DeviceBinding.AuxiliaryLoggedOpenings
import Socket.Proofs.Unforge.Cases

/-! # Pre-nonce issuance and the BBS issuance case split

The registered, shared-SHA experiment is wrapped by `preNonceDraw`, as in
`PreNonceAuthentication.lean`. The enrolled key is `Q = secret • p256Generator`.
The issuance phase returns the wallet state, the successful BBS issuance log
and the public nonce. The nonce selects the verifier. The wallet receives its
state, the nonce and `Q`. The issuance log is kept apart from the physical
device signing log.

The opening selector is computed from one BBS extractor return at the
original retained view and a candidate second BBS proof. For a compatible pair
the return is classified as follows:

* the selected openings are the enrolled openings (`enrolledOpenings`);
* a valid BBS signature on a vector absent from the issuance log, at the
  issuer's domain. This is the win condition of `Socket.forgeExp`;
* the issuer's secret scalar. This is the win condition of `Socket.keyExp`;
* an explicit relation among the fixed generators. This is the win condition
  of `Socket.relExp`.

The second proof is supplied by an arbitrary selector on the search record.
Failure to supply a compatible second proof is charged as an explicit event.
This module does not construct that pair. It also does not bound the four
events against their break experiments.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

section Split

/-- The BBS extractor return at the original retained view and a second BBS proof. -/
def bbsExtract (a : Obs) (b : (v.scalar 0).Proof) : CoreResult BLSScalar G1 L :=
  v.core.extract ((v.scalar 0).statement a.output) ((v.scalar 0).proof a.output) b

/-- The original BBS proof and the second proof form a transcript pair at the
original core statement. -/
def BbsPairAt (a : Obs) (b : (v.scalar 0).Proof) : Prop :=
  (v.scalar 0).fs.TranscriptPair ((v.scalar 0).statement a.output) ((v.scalar 0).proof a.output) b

/-- The device openings selected, in EV-3 order, from one extractor return.
A return other than a signature selects no openings. -/
def selectedCoreOpenings : CoreResult BLSScalar G1 L → DeviceOpenings
  | .sig ops _ _ _ => (deviceWire v.codec).map fun i => ops.getD i (0, 0)
  | .key _ => []
  | .genRel _ => []

/-- A valid BBS signature at the issuer's domain on a vector the issuer never
signed. This is the win condition of `Socket.forgeExp`. -/
def UnissuedBbsSignature (k : I.K) (issued : List (Fin L → BLSScalar)) (a : Obs) (b : (v.scalar 0).Proof) :
    Prop :=
  ∃ ops m A e, bbsExtract pg v a b = .sig ops m A e ∧
    SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) m A e ∧ m ∉ issued

/-- The extractor returned the issuer's secret scalar. This is the win
condition of `Socket.keyExp`. -/
def IssuerKeyExposure (k : I.K) (a : Obs) (b : (v.scalar 0).Proof) : Prop :=
  ∃ e, bbsExtract pg v a b = .key e ∧ -e = I.sk k

/-- The extractor returned an explicit relation among the fixed generators.
This is the win condition of `Socket.relExp`. -/
def GeneratorRelationAt (a : Obs) (b : (v.scalar 0).Proof) : Prop :=
  ∃ m, bbsExtract pg v a b = .genRel m ∧
    IsGenRel (allGens v.core.sg pg) ([1, v.core.domain ((v.scalar 0).statement a.output)] ++ List.ofFn m ++ [0, 0])

/-- A compatible BBS pair at an accepted original view of the issuer key gives
the enrolled openings for the specific list selected from the extractor
return, or one of the three named break events. The issuance policy, the
EV-3 positions, the decoded core vector and the issuer-domain readback
(`DomOK`, A.6.2.3) are explicit premises. -/
theorem issuance_case_split_on_disclosures (k : I.K) (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ o, v.ok o = true → ∀ m ∈ issued,
      (∀ jv ∈ v.core.disclosed ((v.scalar 0).statement o), m jv.1 = jv.2) →
      matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (a : Obs) (b : (v.scalar 0).Proof)
    (hok : v.ok a.output = true) (hpk : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (pair : BbsPairAt pg v a b) :
    enrolledOpenings pg v a Q (selectedCoreOpenings pg v (bbsExtract pg v a b)) ∨
      UnissuedBbsSignature pg v k issued a b ∨ IssuerKeyExposure pg v k a b ∨
      GeneratorRelationAt pg v a b := by
  have sound : coreHolds v.core.sg pg (I.sk k) v.core.domain v.core.commitments v.core.committedIndexes
      v.core.disclosed ((v.scalar 0).statement a.output) (bbsExtract pg v a b) :=
    v.core.sound k _ _ b hpk pair
  have dom : v.core.domain ((v.scalar 0).statement a.output) = I.dom (I.pk k) := by
    rw [domOK _ hok, hpk]
  obtain ⟨len, pos⟩ := positions _ hok hpk
  cases hres : bbsExtract pg v a b with
  | sig ops m A e =>
      rw [hres] at sound
      by_cases mem : m ∈ issued
      · left
        have matchTarget := policy a.output hok m mem sound.2.2.1
        exact enrolledOpenings_of_loggedVector pg v a k Q enrollment ops m A e [m] (by simp) signedIndex
          (by simpa using matchTarget) len pos sound (coreDecoded _ hok) dom
      · refine Or.inr (Or.inl ⟨ops, m, A, e, hres, ?_, mem⟩)
        rw [← dom]
        exact sound.2.2.2
  | key e =>
      rw [hres] at sound
      exact Or.inr (Or.inr (Or.inl ⟨e, hres, (eq_neg_of_add_eq_zero_left sound).symm⟩))
  | genRel m =>
      rw [hres] at sound
      exact Or.inr (Or.inr (Or.inr ⟨m, hres, isGenRel_bm _ _ _ _ sound⟩))

/-- The original single-enrollment case is the specialization to a uniform issuance policy. -/
theorem issuance_case_split (k : I.K) (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ m ∈ issued, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (a : Obs) (b : (v.scalar 0).Proof)
    (hok : v.ok a.output = true) (hpk : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (pair : BbsPairAt pg v a b) :
    enrolledOpenings pg v a Q (selectedCoreOpenings pg v (bbsExtract pg v a b)) ∨
      UnissuedBbsSignature pg v k issued a b ∨ IssuerKeyExposure pg v k a b ∨
      GeneratorRelationAt pg v a b :=
  issuance_case_split_on_disclosures pg v k Q enrollment issued signedIndex
    (fun _ _ m hm _ => policy m hm) domOK coreDecoded positions a b hok hpk pair

end Split

section Draw

variable {State : Type} {Nonce : Type} [SampleableType Nonce]

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Every issuance log returned by `preNonceDraw` satisfies the issuance
policy, and each logged vector received a signature. -/
theorem preNonceDraw_policy (k : I.K) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (z : (State × List (Fin L → BLSScalar)) × Nonce)
    (hz : z ∈ support (preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce))) :
    ∀ m ∈ z.1.2, matchesIssuedDeviceValues signedIndex issuedLimbs m = true :=
  fun m hm => (preNonceDraw_supported I k Q signedIndex issuedLimbs pre z hz m hm).1

/-- For every drawn issuance log and nonce, the labelled log is in scope for
each accepted output of the selected verifier at the issuer key. -/
theorem preNonceDraw_scope (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q) (signedIndex : Fin limbs → Fin L)
    (positions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (z : (State × List (Fin L → BLSScalar)) × Nonce)
    (hz : z ∈ support (preNonceDraw I k Q signedIndex enrollment.issuedLimbs pre (Nonce := Nonce)))
    (o : Out) (hok : (verifier z.2).ok o = true)
    (hpk : (verifier z.2).core.pk (((verifier z.2).scalar 0).statement o) = I.pk k) :
    SingleEnrollmentIssuances (codec := (verifier z.2).codec) (verifier z.2).scalar pg (verifier z.2).core
      enrollment (enrolledIssuerLog I k Q z.1.2) o := by
  obtain ⟨len, pos⟩ := positions z.2 o hok hpk
  exact enrolledIssuerLog_scope (codec := (verifier z.2).codec) k pg (verifier z.2).scalar (verifier z.2).core
    enrollment z.1.2 signedIndex (preNonceDraw_policy k Q signedIndex enrollment.issuedLimbs pre z hz) o len pos

end Draw

section Bound

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- The openings selected from an optional second BBS proof. -/
def selectedFromSecond (a : Obs) : Option (v.scalar 0).Proof → DeviceOpenings
  | some b => selectedCoreOpenings pg v (bbsExtract pg v a b)
  | none => []

/-- No compatible second BBS proof was supplied for the original view. -/
def BbsPairMissing (a : Obs) (second : Option (v.scalar 0).Proof) : Prop :=
  ¬ ∃ b, second = some b ∧ BbsPairAt pg v a b

/-- The supplied second BBS proof yields one of the three named break events. -/
def IssuanceBreak (k : I.K) (issued : List (Fin L → BLSScalar)) (a : Obs)
    (second : Option (v.scalar 0).Proof) : Prop :=
  ∃ b, second = some b ∧
    (UnissuedBbsSignature pg v k issued a b ∨ IssuerKeyExposure pg v k a b ∨ GeneratorRelationAt pg v a b)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Failure of attribution for the selected openings is a missing pair or a named break. -/
theorem not_enrolled_split_on_disclosures (k : I.K) (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ o, v.ok o = true → ∀ m ∈ issued,
      (∀ jv ∈ v.core.disclosed ((v.scalar 0).statement o), m jv.1 = jv.2) →
      matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (a : Obs) (second : Option (v.scalar 0).Proof)
    (hok : v.ok a.output = true) (hpk : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (failed : ¬ enrolledOpenings pg v a Q (selectedFromSecond pg v a second)) :
    BbsPairMissing pg v a second ∨ IssuanceBreak pg v k issued a second := by
  cases second with
  | none => exact Or.inl (by rintro ⟨b, hb, _⟩; cases hb)
  | some b =>
      by_cases hp : BbsPairAt pg v a b
      · rcases issuance_case_split_on_disclosures pg v k Q enrollment issued signedIndex policy domOK coreDecoded positions
          a b hok hpk hp with henrolled | hunissued | hkey | hrel
        · exact (failed henrolled).elim
        · exact Or.inr ⟨b, rfl, Or.inl hunissued⟩
        · exact Or.inr ⟨b, rfl, Or.inr (Or.inl hkey)⟩
        · exact Or.inr ⟨b, rfl, Or.inr (Or.inr hrel)⟩
      · refine Or.inl ?_
        rintro ⟨b', hb, hp'⟩
        cases hb
        exact hp hp'

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Specialize the replay split when every successful issuance carries the target key. -/
theorem not_enrolled_split (k : I.K) (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ m ∈ issued, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (a : Obs) (second : Option (v.scalar 0).Proof)
    (hok : v.ok a.output = true) (hpk : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (failed : ¬ enrolledOpenings pg v a Q (selectedFromSecond pg v a second)) :
    BbsPairMissing pg v a second ∨ IssuanceBreak pg v k issued a second :=
  not_enrolled_split_on_disclosures pg v k Q enrollment issued signedIndex
    (fun _ _ m hm _ => policy m hm) domOK coreDecoded positions a second hok hpk failed

/-- An accepted registered score is at the issuer key on an accepted output. -/
theorem registeredScore_accepts (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat)
    (nonce : ByteArray) (o : Obs × SigningLog)
    (accepted : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true) :
    v.ok o.1.output = true ∧ v.core.pk ((v.scalar 0).statement o.1.output) = I.pk k := by
  classical
  simp only [registeredScore, innerScore, nativeAccepts, Bool.and_eq_true] at accepted
  have guard := @of_decide_eq_true _ (Classical.propDecidable _) accepted.1.2
  exact ⟨accepted.1.1, guard.2.2.2⟩

/-- The registered acceptance inequality with the attribution term replaced by
an explicit missing-pair event and the three named BBS break events. The
selector `second` is arbitrary. The outside SHA and SHAKE tables, the device
signing secret and the issuance log are fixed. -/
def RegisteredIssuanceSplitBound (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat)
    (nonce : ByteArray) (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v)
    (log : SigningLog) (qH qG ht hx T U : Nat) (Q : P256Point) (issued : List (Fin L → BLSScalar))
    (second : SearchRecord Obs limbs cfg.reps T U → Option (v.scalar 0).Proof) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
  let rounds := scheduledRound profile
  let run := registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U
  let views := selectedViews (T := T) (U := U) fits outside rounds score (fun o => o.binding)
  let kept := fun z : SearchRecord Obs limbs cfg.reps T U =>
    changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair z) = true ∧
      ¬searchMiss fits outside rounds z.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) z.2.1.2 z.2.2
  let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
  let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
    trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
  let verify := fun w => observedExperiment (profile := profile) pg v secret (sha outside w) outsideShake wallet parsed log
  let oracleDraw := ($ᵗ World limbs cfg.reps : ProbComp _)
  let e := (Pr{let r ← oracleDraw >>= verify}[firstGood (fun _ => score) r = true]).toReal
  let outcome := fun z => selectedRecovery pg v outside GT HT valid (views z) Q
      (selectedFromSecond pg v (views z).original (second z)) ∨
    selectedCollision pg v rounds (sha outside z.2.1.2) parsed (views z) ∨
    BbsPairMissing pg v (views z).original (second z) ∨
    IssuanceBreak pg v k issued (views z).original (second z)
  e^2 ≤ ((qG+1 : Nat) : ℝ) *
    ((Pr{let z ← run}[kept z ∧ outcome z] + min 1 loss).toReal + e / (2^128 : Nat))

/-- `enrolled_registered_bound` with the opening selector taken from the BBS
extractor return of an arbitrary second-proof selector. Attribution failure
is replaced by a missing compatible pair or a named break. -/
theorem enrolled_registered_bound_of_issuanceSplit (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom)
    (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG : Nat) (shaBudget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge qH)
    (shakeBudget : IsQueryBoundP wallet asksShake qG) (ht hx T U : Nat) (Q : P256Point)
    (enrollment : DeviceEnrollment cfg.bx Q) (issued : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ m ∈ issued, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (domOK : ∀ o, v.ok o = true →
      v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ o, v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (second : SearchRecord Obs limbs cfg.reps T U → Option (v.scalar 0).Proof)
    (framed : ∀ o : Obs × SigningLog, registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    RegisteredIssuanceSplitBound (profile := profile) pg v GT HT valid k schemaWidth nonce outside secret
      outsideShake wallet parsed log qH qG ht hx T U Q issued second := by
  classical
  unfold RegisteredIssuanceSplitBound
  intro fits score rounds run views kept cost loss verify oracleDraw e outcome
  let core := fun z => selectedFromSecond pg v (views z).original (second z)
  have base := enrolled_registered_bound (profile := profile) pg v indexFits GT HT valid k schemaWidth nonce
    outside secret outsideShake wallet parsed log qH qG shaBudget shakeBudget ht hx T U Q core framed
  refine le_trans base ?_
  have mono : Pr{let z ← run}[kept z ∧ (selectedRecovery pg v outside GT HT valid (views z) Q (core z) ∨
        selectedCollision pg v rounds (sha outside z.2.1.2) parsed (views z) ∨
        ¬ enrolledOpenings pg v (views z).original Q (core z))] ≤
      Pr{let z ← run}[kept z ∧ outcome z] := by
    apply prEvent_mono_of_support
    intro z _ ⟨good, old⟩
    refine ⟨good, ?_⟩
    rcases old with recovered | collision | failed
    · exact Or.inl recovered
    · exact Or.inr (Or.inl collision)
    · obtain ⟨changed, _⟩ := good
      have scored : score ((z.2.1.1 z.2.1.2).1.1) = true := by
        simp only [changedGood, firstGood, recordPair, Bool.and_eq_true] at changed
        exact changed.1.1.1
      obtain ⟨hok, hpk⟩ := registeredScore_accepts (profile := profile) pg v GT HT valid k schemaWidth nonce _ scored
      exact Or.inr (Or.inr (not_enrolled_split pg v k Q enrollment issued signedIndex policy domOK coreDecoded
        positions (views z).original (second z) hok hpk failed))
  have finite : Pr{let z ← run}[kept z ∧ outcome z] + min 1 loss ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, lt_top_iff_ne_top.mp ((min_le_left 1 loss).trans_lt (by simp))⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (ENNReal.toReal_mono finite (add_le_add mono le_rfl)) le_rfl)
    (by positivity)

/-- The pre-nonce wrapper. For every issuance state, issuance log and nonce
returned by `preNonceDraw` at `Q = secret • p256Generator`, the registered
experiment of the nonce-selected verifier and the wallet continuation
(receiving its state, the nonce and `Q`) satisfies the split inequality.
The issuance log is the BBS log returned by the draw. The device signing log
`log` is separate. -/
theorem enrolled_registered_bound_preNonce {State Nonce : Type} [SampleableType Nonce]
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U : Nat)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (second : ∀ n, SearchRecord Obs limbs cfg.reps T U → Option ((verifier n).scalar 0).Proof)
    (framed : ∀ n (o : Obs × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (z : (State × List (Fin L → BLSScalar)) × Nonce)
    (hz : z ∈ support (preNonceDraw I k (secret • p256Generator) signedIndex enrollment.issuedLimbs pre
      (Nonce := Nonce))) :
    RegisteredIssuanceSplitBound (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth (encodeNonce z.2)
      outside secret outsideShake (wallet z.1.1 z.2 (secret • p256Generator)) (parsed z.2) log qH qG ht hx T U
      (secret • p256Generator) z.1.2 (second z.2) :=
  enrolled_registered_bound_of_issuanceSplit (profile := profile) pg (verifier z.2) indexFits GT HT valid k
    schemaWidth (encodeNonce z.2) outside secret outsideShake (wallet z.1.1 z.2 (secret • p256Generator))
    (parsed z.2) log qH qG (shaBudget z.1.1 z.2) (shakeBudget z.1.1 z.2) ht hx T U (secret • p256Generator)
    enrollment z.1.2 signedIndex (preNonceDraw_policy k _ signedIndex enrollment.issuedLimbs pre z hz)
    (domOK z.2) (coreDecoded z.2) (positions z.2) (second z.2) (framed z.2)

end Bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
