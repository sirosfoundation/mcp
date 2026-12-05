-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSearch
import Socket.Proofs.Unforge.World

/-! # Reductions from the pre-nonce BBS replay experiment

Three adversaries against the named BBS games. Each runs the public
pre-issuance phase against its issuer oracle through a policy filter, draws
the nonce, and then runs the joint registered and BBS replay experiment
locally, with the device secret, the outside tables and the wallet
continuation as fixed parameters. Under `signImpl` the policy filter is
exactly `singleEnrollmentSignImpl`, so the game's issuance log is the log
returned by `preNonceDraw`. The issuer is queried only in the issuance phase.

* `forgeExp`: the extracted signature `(m, A, e)`;
* `keyExp`: `-e` from an extracted key return;
* `relExp`: the generator relation `[1, dom] ++ m ++ [0, 0]`; this reduction
  samples the issuer key itself.

Each output uses only the issuer's public key: the BBS replay test needs the
registered score, which depends on the key only through `I.pk k`.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot
  AuxiliaryXmd AuxiliaryTrials

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-! ## Averaging a quadratic bound with an additive constant -/

private noncomputable def rate (P : ProbComp Bool) := (Pr{let b ← P}[b = true]).toReal

private theorem average_query (n : Nat) (next : Fin (n+1) → ProbComp Bool) :
    rate (liftM (unifSpec.query n) >>= next) = (∑ i, rate (next i)) / (n+1 : Nat) := by
  unfold rate
  rw [prEvent_bind_eq_sum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prEvent_liftM_query_eq_card_div]
  have one : (Finset.univ.filter (fun x : unifSpec.Range n => x = i)) = {i} := by ext x; simp
  rw [one, Finset.card_singleton]
  simp [ENNReal.toReal_mul, ENNReal.toReal_add, div_eq_inv_mul]

/-- Average a quadratic acceptance bound over a common draw, retaining each named reduction with coefficient one. -/
theorem mix_rate_const_family {S J : Type} [Fintype J] (draw : ProbComp S) (first : S → ProbComp Bool) (second : J → S → ProbComp Bool) (Q N c : ℝ)
    (bound : ∀ s ∈ support draw,
      (Pr{let b ← first s}[b = true]).toReal ^ 2 ≤
        Q * ((∑ j, (Pr{let b ← second j s}[b = true]).toReal) + c + (Pr{let b ← first s}[b = true]).toReal / N)) :
    (Pr{let b ← draw >>= first}[b = true]).toReal ^ 2 ≤
      Q * ((∑ j, (Pr{let b ← draw >>= second j}[b = true]).toReal) + c +
        (Pr{let b ← draw >>= first}[b = true]).toReal / N) := by
  change rate (draw >>= first) ^ 2 ≤ Q * ((∑ j, rate (draw >>= second j)) + c + rate (draw >>= first) / N)
  induction draw using OracleComp.inductionOn with
  | pure s =>
    simp only [pure_bind]
    exact bound s (by simp)
  | query_bind n next ih =>
    let e := fun i => rate (next i >>= first)
    let p := fun i => ∑ j, rate (next i >>= second j)
    have localBound i : e i ^ 2 ≤ Q * (p i + c + e i / N) :=
      ih i fun s hs => bound s ((mem_support_bind_iff _ _ _).mpr ⟨i, mem_support_query n i, hs⟩)
    have cs : (∑ i, e i)^2 ≤ ((n+1 : Nat) : ℝ) * ∑ i, e i^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ => 1) e
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    simp only [bind_assoc, average_query]
    have mean : (∑ j, (∑ i, rate (next i >>= second j)) / (n+1 : Nat)) = (∑ i, p i) / (n+1 : Nat) := by
      rw [← Finset.sum_div,Finset.sum_comm]
    rw [mean]
    change ((∑ i, e i) / ((n+1 : Nat) : ℝ))^2 ≤
      Q * ((∑ i, p i) / ((n+1 : Nat) : ℝ) + c + ((∑ i, e i) / ((n+1 : Nat) : ℝ))/N)
    let count : ℝ := ((n+1 : Nat) : ℝ)
    have positive : 0 < count := by dsimp [count]; positivity
    have combined := cs.trans (mul_le_mul_of_nonneg_left total positive.le)
    calc
      _ = (∑ i, e i)^2 / count^2 := div_pow ..
      _ ≤ (count * (Q * ((∑ i, p i) + count * c + (∑ i, e i)/N))) / count^2 := by
          gcongr
      _ = _ := by
        field_simp [positive.ne']
        simp only [count]
        ring

/-- A mixture of environments keeps the quadratic bound with a constant term. -/
theorem mix_rate_const {S : Type} (draw : ProbComp S) (first second : S → ProbComp Bool) (Q N c : ℝ)
    (bound : ∀ s ∈ support draw,
      (Pr{let b ← first s}[b = true]).toReal ^ 2 ≤
        Q * ((Pr{let b ← second s}[b = true]).toReal + c + (Pr{let b ← first s}[b = true]).toReal / N)) :
    (Pr{let b ← draw >>= first}[b = true]).toReal ^ 2 ≤
      Q * ((Pr{let b ← draw >>= second}[b = true]).toReal + c +
        (Pr{let b ← draw >>= first}[b = true]).toReal / N) := by
  simpa only [Fintype.sum_unique] using
    mix_rate_const_family (J := Unit) draw first (fun _ => second) Q N c (by simpa only [Fintype.sum_unique] using bound)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-! ## The registered score at a public key -/

/-- `registeredScore` with the issuer key given by its public key. -/
noncomputable def registeredScoreAt (GT HT : Tom) (valid : cfg.Valid) (pk : I.PK) (schemaWidth : Nat)
    (nonce : ByteArray) (trace : Obs × SigningLog) : Bool :=
  let obs := trace.1
  let e := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    (fun _ => InnerDigestSigning.p256Representative obs.inner) pg GT HT v.ok
    (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonce ∧
      DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
      Signing.MessageFresh trace.2 (innerMessage pg v o) ∧ v.core.pk ((v.scalar 0).statement o) = pk)
    obs.output (Fin.lastCases (.inr (e (obs.binding, obs.words)).1) (fun i => .inl (obs.scalars i)))

theorem registeredScore_at (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) :
    registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce =
      registeredScoreAt (profile := profile) pg v GT HT valid (I.pk k) schemaWidth nonce := rfl

/-! ## Forwarding the pre-issuance phase to the issuer oracle -/

section Forward

variable {State Nonce : Type} [SampleableType Nonce]

/-- Forward the admitted signing queries to the issuer oracle and refuse
the others locally; coins pass through. -/
def policyForward (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat) :
    QueryImpl (unifSpec + SignSpec BLSScalar G1 L) (OracleComp (unifSpec + SignSpec BLSScalar G1 L))
  | .inl n => (unifSpec + SignSpec BLSScalar G1 L).query (.inl n)
  | .inr m => if matchesIssuedDeviceValues signedIndex issuedLimbs m then
      (unifSpec + SignSpec BLSScalar G1 L).query (.inr m) else pure none

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Under the issuer oracle the policy filter is the restricted issuer. -/
theorem policyForward_world (k : I.K) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat) {α : Type}
    (oa : OracleComp (unifSpec + SignSpec BLSScalar G1 L) α) (log : List (Fin L → BLSScalar)) :
    (simulateQ (signImpl I k) (simulateQ (policyForward signedIndex issuedLimbs) oa)).run log =
      (simulateQ (singleEnrollmentSignImpl I k signedIndex issuedLimbs) oa).run log := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    cases t with
    | inl n =>
      simp only [policyForward, singleEnrollmentSignImpl, simulateQ_spec_query]
      exact bind_congr fun z => ih z.1 z.2
    | inr m =>
      by_cases admitted : matchesIssuedDeviceValues signedIndex issuedLimbs m = true
      · simp only [policyForward, singleEnrollmentSignImpl, admitted, ite_true, simulateQ_spec_query]
        exact bind_congr fun z => ih z.1 z.2
      · simp only [policyForward, singleEnrollmentSignImpl, admitted, Bool.false_eq_true, ite_false,
          simulateQ_pure, StateT.run_pure, pure_bind]
        exact ih none log

/-- An adversary against an issuer game: the public pre-issuance phase with
the policy filter, the nonce, and a local continuation. -/
noncomputable def preNonceAdversary {β X : Type} (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → X) (pk : I.PK) :
    OracleComp (unifSpec + SignSpec BLSScalar G1 L) X := do
  let st ← simulateQ (policyForward signedIndex issuedLimbs) (pre pk Q)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + SignSpec BLSScalar G1 L)
  let b ← liftComp (cont st n) (unifSpec + SignSpec BLSScalar G1 L)
  pure (out pk st n b)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Under the issuer oracle the adversary runs `preNonceDraw` and the
continuation, and the oracle's log is the drawn issuance log. -/
theorem preNonceAdversary_world {β X : Type} (k : I.K) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → X) :
    (simulateQ (signImpl I k) (preNonceAdversary Q signedIndex issuedLimbs pre cont out (I.pk k))).run [] =
      (do let z ← preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)
          let b ← cont z.1.1 z.2
          pure (out (I.pk k) z.1.1 z.2 b, z.1.2)) := by
  unfold preNonceAdversary preNonceDraw
  simp only [simulateQ_bind, StateT.run_bind, policyForward_world, Socket.signImpl_liftComp, bind_map_left,
    simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]

end Forward

/-! ## The three games as events of one issuance-and-continuation run -/

section Games

variable {State Nonce : Type} [SampleableType Nonce] {β : Type}

/-- The issuer key, the pre-nonce draw and the continuation's output. -/
noncomputable def issuanceRun (Q : P256Point) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) :
    ProbComp (I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × β) := do
  let k ← I.keyGen
  let z ← preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)
  let b ← cont z.1.1 z.2
  pure (k, z, b)

open Classical in
theorem adv_forge_preNonce (sg : SigGens G1 L) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → (Fin L → BLSScalar) × G1 × BLSScalar) :
    adv (forgeExp I sg (preNonceAdversary Q signedIndex issuedLimbs pre cont out)) =
      Pr{let t ← issuanceRun Q signedIndex issuedLimbs pre cont}[
        SigEq sg (I.dom (I.pk t.1)) (I.sk t.1) (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).1
          (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).2.1 (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).2.2 ∧
        (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).1 ∉ t.2.1.1.2] := by
  unfold adv forgeExp
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr (issuanceRun Q signedIndex issuedLimbs pre cont)
    (fun t => pure (decide (SigEq sg (I.dom (I.pk t.1)) (I.sk t.1) (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).1
      (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).2.1 (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).2.2 ∧
      (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2).1 ∉ t.2.1.1.2))) _ (fun _ => by congr))
  unfold issuanceRun
  simp only [preNonceAdversary_world, bind_assoc, pure_bind]
  refine congrArg (fun mx : ProbComp Bool => Pr{let b ← mx}[b = true]) ?_
  apply bind_congr; intro k
  apply bind_congr; intro z
  apply bind_congr; intro b
  exact congrArg pure (decide_eq_decide.mpr Iff.rfl)

omit [AddCommGroup G1] in
theorem adv_key_preNonce (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → BLSScalar) :
    adv (keyExp I (preNonceAdversary Q signedIndex issuedLimbs pre cont out)) =
      Pr{let t ← issuanceRun Q signedIndex issuedLimbs pre cont}[
        out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2 = I.sk t.1] := by
  unfold adv keyExp
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr (issuanceRun Q signedIndex issuedLimbs pre cont)
    (fun t => pure (decide (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2 = I.sk t.1))) _ (fun _ => by congr))
  unfold issuanceRun
  simp only [preNonceAdversary_world, bind_assoc, pure_bind]

/-- The relation adversary plays the issuer itself. -/
noncomputable def preNonceRelation (Q : P256Point) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → List BLSScalar) :
    ProbComp (List BLSScalar) :=
  (fun t => out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2) <$> issuanceRun Q signedIndex issuedLimbs pre cont

open Classical in
theorem adv_rel_preNonce (gens : List G1) (Q : P256Point) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (cont : State → Nonce → ProbComp β) (out : I.PK → State → Nonce → β → List BLSScalar) :
    adv (relExp gens (preNonceRelation Q signedIndex issuedLimbs pre cont out)) =
      Pr{let t ← issuanceRun Q signedIndex issuedLimbs pre cont}[
        IsGenRel gens (out (I.pk t.1) t.2.1.1.1 t.2.1.2 t.2.2)] := by
  unfold adv relExp preNonceRelation
  rw [bind_map_left]
  exact Socket.prEvent_bind_pure_congr _ _ _ (fun _ => rfl)

end Games

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
