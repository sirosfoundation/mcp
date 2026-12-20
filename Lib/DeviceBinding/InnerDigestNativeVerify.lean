-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNative
import DeviceBinding.InnerDigestLogicalFixed

/-! # The shared-inner-digest native verifier

The three native scalar scans, the message digest and outer binding read, and
all native raw challenge derivations use the original prover's caches. The
verifier sees the same message digest used for signing and scores freshness
using the original message bytes recorded by the signing oracle. -/

namespace DeviceBinding.InnerDigestNative

open OracleComp OracleSpec ENNReal Socket Star

set_option exponentiation.threshold 1024

variable {limbs reps : Nat} {Out A : Type}

abbrev AuxSpec (limbs reps : Nat) := (ScalarKey →ₒ Nat) + (DerivationKey limbs reps →ₒ FieldWord)
abbrev AuxState (limbs reps : Nat) := Cache ScalarKey FieldWord × Cache (DerivationKey limbs reps) FieldWord
abbrev SignedSpec (limbs reps : Nat) := InnerDigestSigning.Spec ByteArray (BindingTail limbs reps) P256Scalar

/-- Interpret the independent scalar and raw device derivation ports. -/
noncomputable def auxImpl : QueryImpl (AuxSpec limbs reps) (StateT (AuxState limbs reps) ProbComp)
  | .inl key => fun st => (fun r => (bbsScalarView r.1, r.2, st.2)) <$> (roStep key).run st.1
  | .inr key => fun st => (fun r => (r.1, st.1, r.2)) <$> (roStep key).run st.2

/-- The actual native verifier reads without discarding the shared inner digest. -/
structure Observation (Out : Type) (limbs reps : Nat) where
  output : Out
  scalars : Fin 3 → Nat
  inner : BindingDigest
  binding : BindingDigest
  words : RawDeviceDerivations limbs reps

/-- Read a primitive address from the raw signed verifier interface. -/
def query {t : (Source limbs reps).Domain} : OracleComp (Source limbs reps) ((Source limbs reps).Range t) :=
  (Source limbs reps).query t

/-- Keep each verifier read after the prover, with BBS scans first and device
derivation reads using the actual outer binding answer. -/
noncomputable def withVerifier (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    OracleComp (Source limbs reps) (Observation Out limbs reps) := do
  let o ← P
  let scalar ← seqFin (fun i => query (t := .inr (.inl (scalarKey i o))))
  let d ← query (t := .inl (.inl (.inl (.inr (message o)))))
  let r ← query (t := .inl (.inl (.inr (d, tail o))))
  let words ← Finset.univ.toList.mapM fun i : DeviceDerivationAddress limbs reps =>
    query (t := .inr (.inr (r, i)))
  pure ⟨o, scalar, d, r, fun i => words.getD (@List.idxOf (DeviceDerivationAddress limbs reps) instBEqOfDecidableEq i Finset.univ.toList) default⟩

private def digestCost (inner : Bool) : (SignedSpec limbs reps).Domain → Bool :=
  if inner then InnerDigestSigning.innerCall (F := P256Scalar) else fun t => t matches .inl (.inr _)

/-- Count explicit digest lookups and signing requests together for the inner
role, or only raw binding queries for the outer role. -/
def bridgeCost (inner : Bool) (t : (Source limbs reps).Domain) : Bool :=
  DerivedAuxiliary.baseCost (digestCost (limbs := limbs) (reps := reps) inner) t

private theorem privateCoinsBudget (P : ProbComp A) (inner : Bool) :
    IsQueryBoundP (liftComp P (SignedSpec limbs reps)) (fun t => digestCost (limbs := limbs) (reps := reps) inner t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, ← Nat.zero_add 0]
    have h : IsQueryBoundP ((SignedSpec limbs reps).query (.inl (.inl (.inl n))) : OracleComp (SignedSpec limbs reps) _)
        (fun t => digestCost (limbs := limbs) (reps := reps) inner t = true) 0 :=
      (isQueryBoundP_query_iff _ _ 0).2 (by cases inner <;> change false = true → 0 < 0 <;> simp)
    exact isQueryBoundP_bind h (fun a _ => ih a)

private theorem inline_budget (P : OracleComp (Source limbs reps) A) (start : AuxState limbs reps)
    (inner : Bool) (q : Nat) (hq : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) q) :
    IsQueryBoundP (DerivedAuxiliary.inline auxImpl P start)
      (fun t => digestCost (limbs := limbs) (reps := reps) inner t = true) q := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hq (fun t st => ?_) start
  cases t with
  | inl t =>
    change IsQueryBoundP ((StateT.lift ((SignedSpec limbs reps).query t) : StateT (AuxState limbs reps)
      (OracleComp (SignedSpec limbs reps)) _).run st) _
      (if digestCost (limbs := limbs) (reps := reps) inner t = true then 1 else 0)
    rw [StateT.run_lift, ← Nat.add_zero (if digestCost (limbs := limbs) (reps := reps) inner t = true then 1 else 0)]
    apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 (fun h => ?_)) (fun _ _ => isQueryBoundP_pure _ _ 0)
    simpa only [h, ite_true] using Nat.one_pos
  | inr t => exact privateCoinsBudget ((auxImpl t).run st) inner

private theorem auxFree (inner : Bool) (t : (AuxSpec limbs reps).Domain) :
    IsQueryBoundP (query (limbs := limbs) (reps := reps) (t := .inr t))
      (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) 0 :=
  (isQueryBoundP_query_iff _ _ _).2 (by simp [bridgeCost, DerivedAuxiliary.baseCost])

private theorem scalarFree (inner : Bool) {n : Nat} (key : Fin n → ScalarKey) :
    IsQueryBoundP (seqFin (fun i => query (limbs := limbs) (reps := reps) (t := .inr (.inl (key i)))))
      (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) 0 := by
  induction n with
  | zero => simp [seqFin]
  | succ n ih =>
    rw [seqFin]
    refine isQueryBoundP_bind (n := 0) (m := 0) (auxFree inner _) (fun _ _ => ?_)
    exact isQueryBoundP_bind (m := 0) (ih (fun i => key i.succ)) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem deriveFree (inner : Bool) (r : BindingDigest) (indices : List (DeviceDerivationAddress limbs reps)) :
    IsQueryBoundP (indices.mapM fun i => query (t := .inr (.inr (r, i))))
      (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) 0 := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    rw [List.mapM_cons]
    refine isQueryBoundP_bind (n := 0) (m := 0) (auxFree inner _) (fun _ _ => ?_)
    exact isQueryBoundP_bind (m := 0) ih (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The verifier pays one lookup in each bridge role. The native scalar scan
and all derived challenge calls stay at their independent ideal ports. -/
theorem withVerifier_budget (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) (inner : Bool) (q : Nat)
    (h : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) q) :
    IsQueryBoundP (withVerifier P scalarKey message tail)
      (fun t => bridgeCost (limbs := limbs) (reps := reps) inner t = true) (q + 1) := by
  unfold withVerifier
  refine isQueryBoundP_bind h (fun o _ => ?_)
  refine isQueryBoundP_bind (n := 0) (m := 1) (scalarFree inner (fun i => scalarKey i o)) (fun scalar _ => ?_)
  cases inner
  · have hm : IsQueryBoundP (query (limbs := limbs) (reps := reps) (t := .inl (.inl (.inl (.inr (message o))))))
        (fun t => bridgeCost (limbs := limbs) (reps := reps) false t = true) 0 :=
      (isQueryBoundP_query_iff _ _ _).2 (by change false = true → 0 < 0; simp)
    refine isQueryBoundP_bind (n := 0) (m := 1) hm (fun d _ => ?_)
    refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) (fun r _ => ?_)
    exact isQueryBoundP_bind (m := 0) (deriveFree false r _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · have hm : IsQueryBoundP (query (limbs := limbs) (reps := reps) (t := .inl (.inl (.inl (.inr (message o))))))
        (fun t => bridgeCost (limbs := limbs) (reps := reps) true t = true) 1 :=
      (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
    refine isQueryBoundP_bind (m := 0) hm (fun d _ => ?_)
    have hb : IsQueryBoundP (query (limbs := limbs) (reps := reps) (t := .inl (.inl (.inr (d, tail o)))))
        (fun t => bridgeCost (limbs := limbs) (reps := reps) true t = true) 0 :=
      (isQueryBoundP_query_iff _ _ _).2 (by change false = true → 0 < 0; simp)
    refine isQueryBoundP_bind (m := 0) hb (fun r _ => ?_)
    exact isQueryBoundP_bind (m := 0) (deriveFree true r _) (fun _ _ => isQueryBoundP_pure _ _ 0)

abbrev Trace (Out : Type) (limbs reps : Nat) := (Observation Out limbs reps × AuxState limbs reps) ×
  Signing.PassLog P256Scalar ByteArray

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- The signer receives the P-256 representative of the same word that the
verifier sends to the outer binding oracle. -/
noncomputable def signedProgram (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    OracleComp (InnerSpec ByteArray (BindingTail limbs reps)) (Trace Out limbs reps) :=
  InnerDigestSigning.withSigner
    (fun digest => Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest))
    (DerivedAuxiliary.inline auxImpl (withVerifier P scalarKey message tail) (fun _ => none, fun _ => none)) (0, [])

private theorem programBudget (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps)
    (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) true t = true) qMsg)
    (hb : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) false t = true) qBinding) :
    IsQueryBoundP (signedProgram secret P scalarKey message tail) (· matches .inl (.inr _)) (qMsg + 1) ∧
      IsQueryBoundP (signedProgram secret P scalarKey message tail) (· matches .inr _) (qBinding + 1) := by
  let aux : AuxState limbs reps := (fun _ => none, fun _ => none)
  let p := withVerifier P scalarKey message tail
  let draw := fun digest => Signing.randomizedSign p256XModOrder p256Generator secret
    (InnerDigestSigning.p256Representative digest)
  let p' : OracleComp (SignedSpec limbs reps) _ := DerivedAuxiliary.inline auxImpl p aux
  have hi := inline_budget p aux true _ (withVerifier_budget P scalarKey message tail true qMsg hm)
  have ho := inline_budget p aux false _ (withVerifier_budget P scalarKey message tail false qBinding hb)
  have he : signedProgram secret P scalarKey message tail = InnerDigestSigning.withSigner draw p' (0, []) := rfl
  rw [he]
  constructor
  · convert InnerDigestSigning.withSigner_innerBudget (Tail := BindingTail limbs reps) draw p' (0, []) _ hi using 1
    funext t
    rcases t with (n | msg) | key <;> rfl
  · have ho' : IsQueryBoundP p' (· matches .inl (.inr _)) (qBinding + 1) := by
      refine (isQueryBoundP_congr_pred (p' := fun t => digestCost (limbs := limbs) (reps := reps) false t = true) ?_).2 ho
      rintro (((n | msg) | binding) | msg) <;> simp [digestCost]
    have bound := InnerDigestSigning.withSigner_bindingBudget (Tail := BindingTail limbs reps) draw p' (0, []) (qBinding + 1)
    have hb' : (InnerDigestSigning.withSigner draw p' (0, [])).IsQueryBoundP (· matches .inr _) (qBinding + 1) := by
      convert bound (by
        convert ho' using 1
        funext t
        rcases t with ((n | msg) | key) | msg <;> rfl) using 1
      funext t
      rcases t with (n | msg) | key <;> rfl
    exact hb'

/-- The original shared-digest verifier uses independent ideal inner, binding,
scalar and raw derivation roles, together with the randomized ECDSA signer. -/
noncomputable def original (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    ProbComp (Trace Out limbs reps) :=
  Prod.fst <$> (simulateQ Socket.twoImpl (signedProgram secret P scalarKey message tail)).run (fun _ => none, fun _ => none)

/-- All signed raw observations, including the exact original signing log, can
be scored after replacing digest-keyed binding reads with points of a logical
root table. The verifier contributes one call to each bridge role. -/
theorem original_le_logical (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps)
    (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) true t = true) qMsg)
    (hb : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) false t = true) qBinding)
    (win : Trace Out limbs reps → Prop) :
    Pr{let z ← original secret P scalarKey message tail}[win z] ≤
      Pr{let z ← (Prod.fst <$> (simulateQ InnerDigestLogical.logical
        (signedProgram secret P scalarKey message tail)).run InnerDigestLogical.LogicalState.empty)}[win z] +
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  let pc := signedProgram secret P scalarKey message tail
  let keys := fun _ : Trace Out limbs reps => ([] : List ByteArray)
  let : MeasurableSpace (Trace Out limbs reps) := ⊤
  let : MeasurableSpace (Trace Out limbs reps × List (BindingDigest × (BindingTail limbs reps → BindingDigest))) := ⊤
  obtain ⟨hm', hb'⟩ := programBudget secret P scalarKey message tail qMsg qBinding hm hb
  have h := Socket.derivedBridge (Root := BindingDigest) (I := BindingTail limbs reps) (SubI := BindingDigest)
    keys pc (qMsg + 1) (qBinding + 1) 0 (by
      convert hm' using 1; funext t; rcases t with (n | m) | k <;> rfl) (by
      convert hb' using 1; funext t; rcases t with (n | m) | k <;> rfl) (fun _ => Nat.zero_le _)
  have hp := (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans h
  have hi := InnerDigestLogical.logical_out pc
  let logical := Prod.fst <$> (simulateQ InnerDigestLogical.logical pc).run InnerDigestLogical.LogicalState.empty
  refine (prEvent_le_prEvent_add_measureETVDist _ logical win Measurable.of_discrete).trans ?_
  change Pr{let z ← logical}[win z] + measureETVDist _ (Prod.fst <$>
    (simulateQ InnerDigestLogical.logical pc).run InnerDigestLogical.LogicalState.empty) ≤ _
  rw [← measureETVDist_congr EvalDistEq.rfl hi]
  apply add_le_add le_rfl
  simpa [keys, Socket.twoExp, Socket.tupleExp, pc, original, Functor.map_map] using hp

/-- The logical target may draw all of this original verifier's reachable
inner digests before its first query, without precomputing binding roots. -/
theorem original_le_fixedLogical (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → ScalarKey) (message : Out → ByteArray) (tail : Out → BindingTail limbs reps)
    (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) true t = true) qMsg)
    (hb : IsQueryBoundP P (fun t => bridgeCost (limbs := limbs) (reps := reps) false t = true) qBinding)
    (win : Trace Out limbs reps → Prop) :
    ∃ keys : List ByteArray,
      Pr{let z ← original secret P scalarKey message tail}[win z] ≤
        Pr{let z ← (Signing.Table.prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none) >>= fun cache =>
          simulateQ (Signing.Table.fixed (fun msg => (cache msg).getD 0))
            (InnerDigestLogical.withDigest (signedProgram secret P scalarKey message tail)))}[win z] +
        ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  obtain ⟨keys, he⟩ := InnerDigestLogical.logical_fixed (signedProgram secret P scalarKey message tail)
  refine ⟨keys, ?_⟩
  rw [← he.prEvent_eq]
  exact original_le_logical secret P scalarKey message tail qMsg qBinding hm hb win

end DeviceBinding.InnerDigestNative
