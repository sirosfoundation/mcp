-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigest
import DeviceBinding.CanonicalDeviceKey
import DeviceBinding.InnerDigestSigning
import DeviceBinding.DerivedSignedVerify

namespace DeviceBinding

private def fieldBytes {n : Nat} (bytes : Fin n → Fin 256) : ByteArray :=
  ⟨Array.ofFn (fun i => UInt8.ofFin (bytes i))⟩

private theorem fieldBytes_injective {n : Nat} : Function.Injective (fieldBytes (n := n)) := by
  intro a b h
  have hdata := congrArg ByteArray.data h
  funext i
  have hval := congrArg (fun arr : Array UInt8 => arr[i.val]?) hdata
  rw [show (fieldBytes a).data[i.val]? = some (UInt8.ofFin (a i)) by simp [fieldBytes, i.isLt],
    show (fieldBytes b).data[i.val]? = some (UInt8.ofFin (b i)) by simp [fieldBytes, i.isLt]] at hval
  simpa using congrArg UInt8.toFin (Option.some.inj hval)

/-- The five fixed-width fields are copied verbatim into the canonical binding key. -/
def BindingTail.toBytes (limbs reps : Nat) : BindingTail limbs reps ↪ DeviceBindingTailBytes where
  toFun := fun ⟨k, tr, oc, lk, sm⟩ => ⟨fieldBytes k, fieldBytes tr, fieldBytes oc, fieldBytes lk, fieldBytes sm⟩
  inj' := by
    rintro ⟨k,tr,oc,lk,sm⟩ ⟨k',tr',oc',lk',sm'⟩ h
    have hk := fieldBytes_injective (congrArg DeviceBindingTailBytes.noncePoint h)
    have htr := fieldBytes_injective (congrArg DeviceBindingTailBytes.transfers h)
    have hoc := fieldBytes_injective (congrArg DeviceBindingTailBytes.onCurve h)
    have hlk := fieldBytes_injective (congrArg DeviceBindingTailBytes.link h)
    have hsm := fieldBytes_injective (congrArg DeviceBindingTailBytes.scalarMultiplication h)
    subst k' tr' oc' lk' sm'
    rfl

end DeviceBinding

namespace DeviceBinding.InnerDigestNative

open OracleComp OracleSpec Socket
open DerivedAuxiliary

abbrev ScalarKey := ByteArray × ByteArray
abbrev DerivationKey (limbs reps : Nat) := BindingDigest × DeviceDerivationAddress limbs reps
abbrev Source (limbs reps : Nat) := InnerDigestSigning.Spec ByteArray (BindingTail limbs reps) P256Scalar +
  ((ScalarKey →ₒ Nat) + (DerivationKey limbs reps →ₒ FieldWord))
abbrev Target (limbs reps : Nat) := DerivedAuxiliary.Source LogicalDeviceKey BindingDigest
  (DeviceDerivationAddress limbs reps) FieldWord (SignedAuxSpec ScalarKey P256Scalar ByteArray)

abbrev State (limbs reps : Nat) := Cache BindingDigest ByteArray × Cache (BindingDigest × BindingTail limbs reps) BindingDigest

variable {limbs reps : Nat} {Out : Type}

/-- At fixed inner digests, raw binding queries at an owned digest become
ordinary logical-key calls. The blind fallback cache is held locally. A
signing request updates digest ownership and forwards its original message. -/
noncomputable def forwardImpl (digests : ByteArray → BindingDigest) :
    QueryImpl (Source limbs reps) (StateT (State limbs reps) (OracleComp (Target limbs reps)))
  | .inl (.inl (.inl (.inl n))) => StateT.lift ((Target limbs reps).query (.inl (.inl (.inl n))))
  | .inl (.inl (.inl (.inr msg))) => fun st =>
      let digest := digests msg
      pure (digest, Function.update st.1 digest (some msg), st.2)
  | .inl (.inl (.inr (digest, tail))) => fun st => match st.1 digest with
      | some msg => StateT.lift ((Target limbs reps).query (.inl (.inl (.inr (msg, BindingTail.toBytes limbs reps tail))))) st
      | none => liftComp ((fun z => (z.1, st.1, z.2)) <$> (roStep (digest, tail)).run st.2) (Target limbs reps)
  | .inl (.inr msg) => fun st =>
      (fun r => (r, Function.update st.1 (digests msg) (some msg), st.2)) <$>
        (Target limbs reps).query (.inr (.inr msg))
  | .inr (.inl scalar) => StateT.lift ((Target limbs reps).query (.inr (.inl scalar)))
  | .inr (.inr derivation) => StateT.lift ((Target limbs reps).query (.inl (.inr derivation)))

/-- Prover for the existing native root, derivation, scalar and signing ports.
Only the reverse digest map and blind cache are private to the translation. -/
noncomputable def forward (digests : ByteArray → BindingDigest) (P : OracleComp (Source limbs reps) Out) :
    OracleComp (Target limbs reps) Out :=
  Prod.fst <$> (simulateQ (forwardImpl digests) P).run (fun _ => none, fun _ => none)

theorem forwardSigning (digests : ByteArray → BindingDigest) (msg : ByteArray)
    (st : State limbs reps) : (forwardImpl digests (.inl (.inr msg))).run st =
      (fun r => (r, Function.update st.1 (digests msg) (some msg), st.2)) <$>
        (liftM ((Target limbs reps).query (.inr (.inr msg))) : OracleComp (Target limbs reps) _) := rfl

/-- The locally handled inner calls add no forwarded binding, derivation,
scalar or signing requests. -/
inductive Port where
  | binding | derivation | scalar | signing

/-- The raw binding role pays for all explicit outer queries, whether or not a
query ultimately forwards a logical root. -/
def sourceCost (port : Port) (t : (Source limbs reps).Domain) : Bool := match port, t with
  | .binding, .inl (.inl (.inr _)) => true
  | .derivation, .inr (.inr _) => true
  | .scalar, .inr (.inl _) => true
  | .signing, .inl (.inr _) => true
  | _, _ => false

def targetCost (port : Port) (t : (Target limbs reps).Domain) : Bool := match port, t with
  | .binding, .inl (.inl (.inr _)) => true
  | .derivation, .inl (.inr _) => true
  | .scalar, .inr (.inl _) => true
  | .signing, .inr (.inr _) => true
  | _, _ => false

private theorem privateCoinsBudget {A : Type} (P : ProbComp A) (port : Port) :
    IsQueryBoundP (liftComp P (Target limbs reps)) (fun t => targetCost (limbs := limbs) (reps := reps) port t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, ← Nat.zero_add 0]
    have h : IsQueryBoundP ((Target limbs reps).query (.inl (.inl (.inl n))) : OracleComp (Target limbs reps) _)
        (fun t => targetCost (limbs := limbs) (reps := reps) port t = true) 0 :=
      (isQueryBoundP_query_iff _ _ 0).2 (by cases port <;> simp [targetCost])
    exact isQueryBoundP_bind h (fun a _ => ih a)

private theorem liftBudget (port : Port) (t : (Target limbs reps).Domain) (st : State limbs reps) :
    IsQueryBoundP ((StateT.lift ((Target limbs reps).query t) : StateT (State limbs reps)
      (OracleComp (Target limbs reps)) _).run st) (fun u => targetCost (limbs := limbs) (reps := reps) port u = true)
       (if targetCost (limbs := limbs) (reps := reps) port t = true then 1 else 0) := by
  rw [StateT.run_lift, ← Nat.add_zero (if targetCost (limbs := limbs) (reps := reps) port t = true then 1 else 0)]
  apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 (fun h => ?_)) (fun _ _ => isQueryBoundP_pure _ _ 0)
  simpa only [h, ite_true] using Nat.one_pos

/-- Translating the raw interfaces preserves the individual caps on each
binding, derivation, scalar and physical signing port. -/
theorem forward_budget (digests : ByteArray → BindingDigest) (P : OracleComp (Source limbs reps) Out)
    (port : Port) (q : Nat) (h : IsQueryBoundP P (fun t => sourceCost (limbs := limbs) (reps := reps) port t = true) q) :
    IsQueryBoundP (forward digests P) (fun t => targetCost (limbs := limbs) (reps := reps) port t = true) q := by
  unfold forward
  rw [isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step h (fun t st => ?_) (fun _ => none, fun _ => none)
  rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (scalar | derivation)
  · cases port <;> exact liftBudget _ (.inl (.inl (.inl n))) st
  · exact isQueryBoundP_pure _ _ _
  · change IsQueryBoundP (match st.1 digest with
      | some msg => (StateT.lift ((Target limbs reps).query (.inl (.inl (.inr (msg, BindingTail.toBytes limbs reps tail))))) :
          StateT (State limbs reps) (OracleComp (Target limbs reps)) _).run st
      | none => liftComp ((fun z => (z.1, st.1, z.2)) <$> (roStep (digest, tail)).run st.2) (Target limbs reps)) _ _
    cases hOwn : st.1 digest with
    | none => exact (privateCoinsBudget _ port).mono (Nat.zero_le _)
    | some msg => cases port <;> exact liftBudget _ (.inl (.inl (.inr (msg, BindingTail.toBytes limbs reps tail)))) st
  · rw [forwardSigning, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    cases port <;> simp [targetCost, sourceCost]
  · cases port <;> exact liftBudget _ (.inr (.inl scalar)) st
  · cases port <;> exact liftBudget _ (.inl (.inr derivation)) st

end DeviceBinding.InnerDigestNative
