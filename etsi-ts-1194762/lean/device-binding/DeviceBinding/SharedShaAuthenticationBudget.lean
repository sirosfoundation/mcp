-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationSchedule
import DeviceBinding.SharedShaReplaySigner
import DeviceBinding.SharedShaReplayRegistered

/-! # SHA query charges for the physical authentication and replay compiler -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Star CanonicalFourSlot Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Physical signing and direct SHA calls each read one digest. A scalar
XMD call reads three. Private coins and independent SHAKE cost no SHA calls. -/
def clientShaCharge : Client.Domain → Nat
  | .inl (.inr _) | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => 3
  | .inl (.inl _) | .inr (.inr _) => 0

private theorem rawQuery_budget (key : ByteArray) : IsQueryBoundP (raw key) rawShaQuery 1 :=
  (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

private theorem liftCoins_budget {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P Raw) rawShaQuery 0 := by
  rw [liftComp_eq_liftM]
  refine (isQueryBoundP_congr_pred (fun t => ?_)).2 (isQueryBoundP_liftM_isRight P)
  cases t <;> rfl

private theorem rawCoins_bind {A B : Type} (draw : ProbComp A) (next : A → OracleComp Raw B)
    {q : Nat} (h : ∀ a, IsQueryBoundP (next a) rawShaQuery q) :
    IsQueryBoundP (liftComp draw Raw >>= next) rawShaQuery q := by
  have hb := isQueryBoundP_bind (liftCoins_budget draw) (fun a _ => h a)
  simpa only [Nat.zero_add] using hb

private theorem rawDigest_then_coins {A B : Type} (key : ByteArray)
    (draw : BindingDigest → ProbComp A) (result : A → B) :
    IsQueryBoundP (raw key >>= fun digest => liftComp (draw digest) Raw >>= fun a => pure (result a))
      rawShaQuery 1 :=
  isQueryBoundP_bind (rawQuery_budget key) fun d _ =>
    rawCoins_bind (draw d) _ fun _ => isQueryBoundP_pure _ _ 0

private theorem privateDraws_then_raw {Secret Prepared Run Result : Type}
    (sample : ProbComp Secret) (prepare : Secret → ProbComp Prepared)
    (execute : Secret → Prepared → OracleComp Raw Run) (result : Prepared → Run → Result)
    (q : Nat) (budget : ∀ s st, IsQueryBoundP (execute s st) rawShaQuery q) :
    IsQueryBoundP (do
      let s ← liftComp sample Raw
      let st ← liftComp (prepare s) Raw
      let trace ← execute s st
      pure (result st trace)) rawShaQuery q := by
  refine rawCoins_bind sample _ fun s => rawCoins_bind (prepare s) _ fun st => ?_
  exact isQueryBoundP_bind (budget s st) fun _ _ => isQueryBoundP_pure _ _ 0

private noncomputable def lowerClientImpl (secret : P256Scalar) (shake : ByteArray → Prefix128) :
    QueryImpl Client (StateT SigningLog (OracleComp Raw)) :=
  fun t log => lowerRaw (compileMarked secret shake (Client.query t) log)

private theorem lowerClient_eq {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) :
    (simulateQ (lowerClientImpl secret shake) P).run log = lowerRaw (compileMarked secret shake P log) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih,
        compileMarked_bind]
      exact (simulateQ_bind _ _ _).symm

private theorem lowerClient_step (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (t : Client.Domain) (log : SigningLog) :
    IsQueryBoundP ((lowerClientImpl secret shake t).run log) rawShaQuery (clientShaCharge t) := by
  change IsQueryBoundP (lowerRaw (compileMarked secret shake (Client.query t) log)) rawShaQuery (clientShaCharge t)
  rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key)
  · change IsQueryBoundP ((fun u => (u, log)) <$> (Raw.query (.inl n) : OracleComp Raw (Fin (n + 1))))
      rawShaQuery 0
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro h
    cases h
  · change IsQueryBoundP (lowerRaw (compileMarked secret shake (sign msg) log)) rawShaQuery 1
    rw [compile_sign]
    change IsQueryBoundP (lowerRaw (Signing.ReplayAuxiliary.embed (Aux := ScalarPort) _)) rawShaQuery 1
    rw [lowerRaw_embed]
    let draw (digest : BindingDigest) := Signing.randomizedSign
      p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest)
    exact rawDigest_then_coins msg draw (fun reply => (reply, (Signing.advanceLog (0, log) msg reply).2))
  · change IsQueryBoundP (lowerRaw (compileMarked secret shake (sha key) log)) rawShaQuery 1
    rw [compile_sha]
    simp only [lowerRaw, simulateQ_map, simulateQ_spec_query, isQueryBoundP_map_iff]
    exact rawQuery_budget key
  · change IsQueryBoundP (lowerRaw (compileMarked secret shake (scalar (dst, text)) log)) rawShaQuery 3
    rw [compile_scalar]
    simp only [lowerRaw, simulateQ_map, simulateQ_spec_query, isQueryBoundP_map_iff, nativeExpand]
    exact expand_queryBound text dst
  · change IsQueryBoundP (pure (shake key, log) : OracleComp Raw (Prefix128 × SigningLog)) rawShaQuery 0
    exact isQueryBoundP_pure _ _ 0

/-- The actual raw compiler respects weighted source charges. The count
includes the real digest queried inside every physical signing request. -/
theorem compileRaw_sha_budget {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) (q : Nat)
    (hq : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    IsQueryBoundP (lowerRaw (compileMarked secret shake P log)) rawShaQuery q := by
  rw [← lowerClient_eq, isQueryBoundP_iff_isChargeBound]
  exact hq.run_liftM (lowerClientImpl secret shake)
    (fun t log => (isQueryBoundP_iff_isChargeBound _ _ _).1 (lowerClient_step secret shake t log)) log

/-- Charge the complete chronological replay and verifier read. The bounds
for the supplied capped client include the queries issued by its actual
selection and recovery callbacks. -/
theorem lateProgram_sha_budget (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (qOriginal qReplays : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays) :
    IsQueryBoundP (lateProgram secret shake client fallback) rawShaQuery (qOriginal + qReplays + 1) := by
  rw [show qOriginal + qReplays + 1 = qOriginal + (qReplays + (1 + 0)) by omega]
  unfold lateProgram
  refine isQueryBoundP_bind (compileRaw_sha_budget secret shake _ _ qOriginal hOriginal) (fun initial _ => ?_)
  refine isQueryBoundP_bind (compileRaw_sha_budget secret shake _ _ qReplays (hReplays initial.1.2))
    (fun replay _ => ?_)
  exact isQueryBoundP_bind (rawQuery_budget _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Checking the final strong predicate costs no calls beyond the original,
capped replay and candidate digest reads already made by the client. -/
theorem strongProgram_sha_budget (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (qOriginal qReplays : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays) :
    IsQueryBoundP (strongProgram secret shake client fallback) rawShaQuery (qOriginal + qReplays + 1) := by
  have spent := lateProgram_sha_budget secret shake client fallback qOriginal qReplays hOriginal hReplays
  unfold strongProgram
  exact isQueryBoundP_bind (n := qOriginal + qReplays + 1) (m := 0)
    spent fun _ _ => isQueryBoundP_pure _ _ 0

private theorem clientQuery_charge (t : Client.Domain) :
    PFunctor.FreeM.IsChargeBound (Client.query t : OracleComp Client (Client.Range t))
      clientShaCharge (clientShaCharge t) := by
  rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
  change 0 + clientShaCharge t ≤ clientShaCharge t
  simp

private theorem clientCharge_bind {A B : Type} {P : OracleComp Client A} {next : A → OracleComp Client B}
    {q r : Nat} (h : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (hn : ∀ a, PFunctor.FreeM.IsChargeBound (next a) clientShaCharge r) :
    PFunctor.FreeM.IsChargeBound (P >>= next) clientShaCharge (q + r) := h.bind hn

private theorem clientCharge_map {A B : Type} (P : OracleComp Client A) (f : A → B) (q : Nat)
    (h : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (f <$> P) clientShaCharge q := by
  rw [map_eq_bind_pure_comp]
  change PFunctor.FreeM.IsChargeBound (P >>= fun a => pure (f a)) clientShaCharge (q + 0)
  exact clientCharge_bind h (r := 0) (fun a => PFunctor.FreeM.isChargeBound_pure (f a))

private def derivationShaCharge : DerivationCall → Nat
  | .sha256 _ => 1
  | .shake128 _ => 0
  | .xmd _ _ => 3

private theorem derivation_charge (call : DerivationCall) :
    PFunctor.FreeM.IsChargeBound (derivation call) clientShaCharge (derivationShaCharge call) := by
  cases call with
  | sha256 key => exact clientCharge_map _ _ _ (clientQuery_charge (.inr (.inl (.inl key))))
  | shake128 key => exact clientCharge_map _ _ _ (clientQuery_charge (.inr (.inr key)))
  | xmd text dst =>
      simp only [derivation, nativeExpand, simulateQ_map, expand, raw, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, derivationShaCharge]
      apply clientCharge_map
      have hkey (key : ByteArray) : PFunctor.FreeM.IsChargeBound (sha key) clientShaCharge 1 :=
        clientQuery_charge (.inr (.inl (.inl key)))
      exact clientCharge_bind (hkey _) (r := 2) fun b0 =>
        clientCharge_bind (hkey _) (r := 1) fun b1 =>
          clientCharge_bind (hkey _) (r := 0) fun b2 => PFunctor.FreeM.isChargeBound_pure (output b1 b2)

/-- Physical SHA charge of a native prover request, after all byte-addressed
device derivations have been expanded. -/
def sourceShaCharge {limbs reps : Nat} : (InnerDigestNative.Source limbs reps).Domain → Nat
  | .inl (.inl (.inl (.inl _))) => 0
  | .inl (.inl (.inl (.inr _))) | .inl (.inl (.inr _)) | .inl (.inr _) => 1
  | .inr (.inl _) => 3
  | .inr (.inr (digest, address)) => derivationShaCharge (derivationAddress digest address)

theorem sourceClient_sha_charge {A : Type} {limbs reps : Nat}
    (P : OracleComp (InnerDigestNative.Source limbs reps) A) (q : Nat)
    (hq : PFunctor.FreeM.IsChargeBound P sourceShaCharge q) :
    PFunctor.FreeM.IsChargeBound (source P) clientShaCharge q := by
  have step (t : (InnerDigestNative.Source limbs reps).Domain) :
      PFunctor.FreeM.IsChargeBound (sourceImpl t) clientShaCharge (sourceShaCharge t) := by
    rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (key | ⟨digest, address⟩)
    · exact clientQuery_charge (.inl (.inl n))
    · exact clientQuery_charge (.inr (.inl (.inl msg)))
    · exact clientQuery_charge (.inr (.inl (.inl (bindingAddress digest (BindingTail.toBytes limbs reps tail)))))
    · exact clientQuery_charge (.inl (.inr msg))
    · exact clientQuery_charge (.inr (.inl (.inr key)))
    · exact derivation_charge _
  exact hq.liftM sourceImpl step

private def tripleCharge : Nat →+o Nat where
  toFun := fun n => 3 * n
  map_zero' := by simp
  map_add' := Nat.mul_add 3
  monotone' := fun _ _ h => Nat.mul_le_mul_left 3 h

private theorem sumCharges {A : Type} {limbs reps : Nat}
    {P : OracleComp (InnerDigestNative.Source limbs reps) A}
    {first second : (InnerDigestNative.Source limbs reps).Domain → Nat} {q r : Nat}
    (hfirst : PFunctor.FreeM.IsChargeBound P first q) (hsecond : PFunctor.FreeM.IsChargeBound P second r) :
    PFunctor.FreeM.IsChargeBound P (fun t => first t + second t) (q + r) := by
  have pair : PFunctor.FreeM.IsChargeBound P (fun t b => if b then second t else first t)
      (fun b : Bool => if b then r else q) :=
    PFunctor.FreeM.isChargeBound_pi_iff.2 (fun b => by cases b <;> assumption)
  simpa [Fintype.sum_bool, Nat.add_comm] using pair.sum

/-- Convert the existing physical-message, binding, derivation and scalar
port caps to a SHA charge. An explicit message hash or signing request costs
one, while a field/scalar expansion costs at most three. -/
theorem sourceShaCharge_of_port_bounds {A : Type} {limbs reps : Nat}
    (P : OracleComp (InnerDigestNative.Source limbs reps) A) (qMsg qBinding qDerive qScalar : Nat)
    (hm : IsQueryBoundP P (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := reps) true t = true) qMsg)
    (hb : IsQueryBoundP P (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := reps) .binding t = true) qBinding)
    (hd : IsQueryBoundP P (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := reps) .derivation t = true) qDerive)
    (hs : IsQueryBoundP P (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := reps) .scalar t = true) qScalar) :
    PFunctor.FreeM.IsChargeBound P sourceShaCharge (qMsg + qBinding + 3 * qDerive + 3 * qScalar) := by
  have msg := (isQueryBoundP_iff_isChargeBound _ _ _).1 hm
  have binding := (isQueryBoundP_iff_isChargeBound _ _ _).1 hb
  have derive := ((isQueryBoundP_iff_isChargeBound _ _ _).1 hd).map tripleCharge
  have scalar := ((isQueryBoundP_iff_isChargeBound _ _ _).1 hs).map tripleCharge
  have total := sumCharges (sumCharges (sumCharges msg binding) derive) scalar
  change PFunctor.FreeM.IsChargeBound P _ (qMsg + qBinding + 3 * qDerive + 3 * qScalar) 0 at total
  refine total.mono_charge fun t => ?_
  rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (key | ⟨digest, address⟩)
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 3
  · change derivationShaCharge (derivationAddress digest address) ≤ 3
    cases derivationAddress digest address <;> simp [derivationShaCharge]

private theorem seqFin_charge {A : Type} {n : Nat} (f : Fin n → OracleComp Client A) (q : Nat)
    (h : ∀ i, PFunctor.FreeM.IsChargeBound (f i) clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (seqFin f) clientShaCharge (n * q) := by
  induction n with
  | zero => exact PFunctor.FreeM.isChargeBound_pure Fin.elim0
  | succ n ih =>
      have rest := ih (fun i => f i.succ) (fun i => h i.succ)
      have hnext (first : A) : PFunctor.FreeM.IsChargeBound
          ((seqFin (fun i => f i.succ)) >>= fun tail : Fin n → A => pure (Fin.cons (α := fun _ => A) first tail))
          clientShaCharge (n * q) := by
        exact clientCharge_bind rest (r := 0)
          (fun tail => PFunctor.FreeM.isChargeBound_pure (Fin.cons (α := fun _ => A) first tail))
      simpa only [seqFin, Nat.succ_mul, Nat.add_comm] using clientCharge_bind (h 0) hnext

private def paShaCharge (profile : Profile) : Nat :=
  match profile with
  | .sharedBit => 0
  | .separatePA => 128 * 3

private theorem verifierWords_charge (profile : Profile) (limbs reps : Nat) (digest : BindingDigest) :
    PFunctor.FreeM.IsChargeBound (verifierWords profile limbs reps digest) clientShaCharge
      (limbs * reps + (paShaCharge profile + (3 + 3))) := by
  let derive := fun addr : DeviceDerivationAddress limbs reps => derivation (derivationAddress digest addr)
  have transfers : PFunctor.FreeM.IsChargeBound
      (seqFin (fun j : Fin limbs => seqFin (fun t : Fin reps => derive (.inl (j, t))))) clientShaCharge
      (limbs * reps) := by
    have h := seqFin_charge (fun j : Fin limbs => seqFin (fun t : Fin reps => derive (.inl (j, t))))
      (reps * 1) (fun j => seqFin_charge (fun t : Fin reps => derive (.inl (j, t))) 1 (fun t => derivation_charge _))
    simpa only [Nat.mul_one] using h
  have bits : PFunctor.FreeM.IsChargeBound (derive (.inr (.inr (.inr (.inl ()))))) clientShaCharge 0 :=
    derivation_charge _
  have pa : PFunctor.FreeM.IsChargeBound
      (match profile with
      | .sharedBit => pure (fun _ : SMRound => 0)
      | .separatePA => seqFin (fun i : SMRound => derive (.inr (.inr (.inr (.inr i))))))
      clientShaCharge (paShaCharge profile) := by
    cases profile
    · exact PFunctor.FreeM.isChargeBound_pure _
    · exact seqFin_charge _ 3 (fun _ => derivation_charge _)
  have onCurve : PFunctor.FreeM.IsChargeBound (derive (.inr (.inl ()))) clientShaCharge 3 :=
    derivation_charge _
  have link : PFunctor.FreeM.IsChargeBound (derive (.inr (.inr (.inl ())))) clientShaCharge 3 :=
    derivation_charge _
  cases profile
  · simp only [verifierWords, paShaCharge, pure_bind, Nat.zero_add]
    refine clientCharge_bind transfers fun _ => ?_
    refine clientCharge_bind bits (r := 6) fun _ => ?_
    refine clientCharge_bind onCurve (r := 3) fun _ => ?_
    exact clientCharge_bind link (r := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _
  · simp only [verifierWords, paShaCharge]
    refine clientCharge_bind transfers fun _ => ?_
    refine clientCharge_bind bits (r := 128 * 3 + (3 + 3)) fun _ => ?_
    refine clientCharge_bind pa (r := 6) fun _ => ?_
    refine clientCharge_bind onCurve (r := 3) fun _ => ?_
    exact clientCharge_bind link (r := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _

variable {G1 Tom Out Pre Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)

/-- The observer reads three scalar expansions, the inner and binding
digests, all transfers, and the on-curve, link and optional PA expansions. -/
def registeredVerifierShaCharge (profile : Profile) (limbs reps : Nat) : Nat :=
  limbs * reps + 17 + paShaCharge profile

@[simp] theorem registeredVerifierShaCharge_sharedBit (limbs reps : Nat) :
    registeredVerifierShaCharge .sharedBit limbs reps = limbs * reps + 17 := rfl

@[simp] theorem registeredVerifierShaCharge_separatePA (limbs reps : Nat) :
    registeredVerifierShaCharge .separatePA limbs reps = limbs * reps + 17 + 384 := rfl

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registeredObserve_sha_charge
    (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (parsed : ParsedBindingTail pg v) (out : Out) :
    PFunctor.FreeM.IsChargeBound (observe (profile := profile) pg v parsed out)
      clientShaCharge (registeredVerifierShaCharge profile limbs cfg.reps) := by
  rw [registeredVerifierShaCharge, show limbs * cfg.reps + 17 + paShaCharge profile =
    3 * 3 + (1 + (1 + (limbs * cfg.reps + (paShaCharge profile + (3 + 3)) + 0))) by omega]
  have hscalars := seqFin_charge (fun i : Fin 3 => scalar (registeredScalarAddress pg v i out)) 3
    (fun i => clientQuery_charge (.inr (.inl (.inr (registeredScalarAddress pg v i out)))))
  unfold observe
  refine clientCharge_bind hscalars (fun _ => ?_)
  refine clientCharge_bind (clientQuery_charge (.inr (.inl (.inl _)))) (fun inner => ?_)
  refine clientCharge_bind (clientQuery_charge (.inr (.inl (.inl _)))) (fun binding => ?_)
  exact clientCharge_bind (verifierWords_charge profile limbs cfg.reps binding) (r := 0)
    (fun _ => PFunctor.FreeM.isChargeBound_pure _)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registeredPass_sha_charge
    (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (parsed : ParsedBindingTail pg v)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q : Nat)
    (hq : PFunctor.FreeM.IsChargeBound P sourceShaCharge q) :
    PFunctor.FreeM.IsChargeBound (registeredPass (profile := profile) pg v parsed P)
      clientShaCharge (q + registeredVerifierShaCharge profile limbs cfg.reps) :=
  clientCharge_bind (sourceClient_sha_charge P q hq) fun out =>
    registeredObserve_sha_charge (profile := profile) pg v parsed out

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The registry-specific original pass adds only the verifier's known SHA
reads to the native prover's weighted budget. The registered issuance and
nonce draw remain private random operations. -/
theorem registeredOriginal_sha_budget [SampleableType Nonce]
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) Pre)
    (P : Pre → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (shake : ByteArray → Prefix128) (q : Nat)
    (hProver : ∀ (secret : {s : P256Scalar // s ≠ 0}) st n, PFunctor.FreeM.IsChargeBound
      (P st n (secret.val • p256Generator)) sourceShaCharge q) :
    IsQueryBoundP (registeredOriginal (profile := profile) pg verifier parsed k width signedIndex pre P shake)
      rawShaQuery (q + registeredVerifierShaCharge profile limbs cfg.reps) := by
  let sample := Signing.sampleSigningKey P256Scalar
  let prepare (secret : {s : P256Scalar // s ≠ 0}) : ProbComp ((Pre × List (Fin L → BLSScalar)) × Nonce) :=
    preNonceDraw I k (secret.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width secret).issuedLimbs pre
  let execute (secret : {s : P256Scalar // s ≠ 0}) (st : (Pre × List (Fin L → BLSScalar)) × Nonce) :=
    lowerRaw (compileMarked secret.val shake (registeredPass (profile := profile) pg
      (verifier st.2) (parsed st.2) (P st.1.1 st.2 (secret.val • p256Generator))) [])
  have thisBudget (secret) (st) : IsQueryBoundP (execute secret st) rawShaQuery
      (q + registeredVerifierShaCharge profile limbs cfg.reps) :=
    compileRaw_sha_budget secret.val shake _ [] _
      (registeredPass_sha_charge (profile := profile) pg (verifier st.2) (parsed st.2) _ q
        (hProver secret st.1.1 st.2))
  have hrw : registeredOriginal (profile := profile) pg verifier parsed k width signedIndex pre P shake = (do
      let secret ← liftComp sample Raw
      let state ← liftComp (prepare secret) Raw
      let trace ← execute secret state
      pure (state.2, state.1.2, trace)) := by
    unfold registeredOriginal
    apply bind_congr
    intro secret
    apply bind_congr
    rintro ⟨⟨state, issued⟩, nonce⟩
    rfl
  rw [hrw]
  generalize hExecute : execute = run at thisBudget ⊢
  generalize hPrepare : prepare = drawState
  generalize hSample : sample = drawKey
  exact privateDraws_then_raw drawKey drawState run (fun st trace => (st.2, st.1.2, trace))
    (q + registeredVerifierShaCharge profile limbs cfg.reps) thisBudget

end DeviceBinding.SharedShaReplay
