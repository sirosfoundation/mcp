-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaFieldReader
import DeviceBinding.SharedShaScalarLift

/-! # Supplying public SHA targets from the native device oracle ports

The scalar port reveals a residue. The simulator samples the remaining
quotient in that residue class. Device field and transfer ports already
return full words; a binding-root reply supplies the high 256 bits.
-/
namespace DeviceBinding.SharedShaReplay.JointRouter
open OracleComp OracleSpec SharedShaXmd
set_option exponentiation.threshold 1024

private def scalarSalt (dst : ByteArray) : Bool :=
  decide (dst ∈ (List.finRange 3).map mixedScalarDST)

private theorem scalarSalt_registered (slot : Fin 3) : scalarSalt (mixedScalarDST slot) = true := by
  simp only [scalarSalt, decide_eq_true_eq]
  exact List.mem_map.mpr ⟨slot, by simp, rfl⟩

private theorem fieldSalt_other (role : FieldRole) : scalarSalt (deviceFieldDST role.tag) = false := by
  cases role <;> simp only [FieldRole.tag] <;> decide

private def addSuffix (digest : BindingDigest) : ProbComp Word48 :=
  (fun suffix => (digest,suffix)) <$> ($ᵗ Prefix128)

/-- Instructions for a single external lookup. `coins` handles a public
XMD call whose bytes do not encode a device or registered scalar challenge. -/
private inductive Need (limbs reps : Nat) where
  | coins
  | scalar (site : TargetKey)
  | root (site : BindingKey limbs reps)
  | derive (site : InnerDigestNative.DerivationKey limbs reps)

private def need {limbs reps : Nat} : Site limbs reps → Need limbs reps
  | .inr (.inl site) => .root site
  | .inr (.inr site) => .derive (site.1, .inl site.2)
  | .inl site =>
    if scalarSalt site.1 then .scalar site
    else match FieldRole.read site with
      | some (digest,role) => .derive (digest,role.derivation)
      | none => .coins

/-- The native sign and issuance handlers do not occur in this query
program. They remain available to the calling authentication game. -/
noncomputable def targetFromNative {limbs reps : Nat} (site : Site limbs reps) :
    OracleComp (InnerDigestNative.Source limbs reps) (Option Word48) := match need site with
  | .coins => liftComp (some <$> ($ᵗ Word48)) _
  | .scalar key => do
      let n ← (InnerDigestNative.Source limbs reps).query (.inr (.inl key))
      liftComp (targetFromScalar n) _
  | .root key => do
      let digest ← (InnerDigestNative.Source limbs reps).query (.inl (.inl (.inr key)))
      liftComp (some <$> addSuffix digest) _
  | .derive key => do
      let w ← (InnerDigestNative.Source limbs reps).query (.inr (.inr key))
      pure (some (toFieldWord.symm w))

theorem targetFromNative_field {limbs reps : Nat} (digest : BindingDigest) (role : FieldRole) :
    targetFromNative (limbs := limbs) (reps := reps) (.inl (role.target digest)) = (do
      let w ← (InnerDigestNative.Source limbs reps).query (.inr (.inr (digest,role.derivation)))
      pure (some (toFieldWord.symm w))) := by
  have different : scalarSalt (role.target digest).1 = false := fieldSalt_other role
  simp only [targetFromNative, need, different, Bool.false_eq_true, ite_false,
    (FieldRole.read_spec _ _ _).mpr rfl]

theorem targetFromNative_scalar {limbs reps : Nat} (slot : Fin 3) (text : ByteArray) :
    targetFromNative (limbs := limbs) (reps := reps) (.inl (mixedScalarDST slot,text)) = (do
      let n ← (InnerDigestNative.Source limbs reps).query (.inr (.inl (mixedScalarDST slot,text)))
      liftComp (targetFromScalar n) _) := by
  simp only [targetFromNative, need, scalarSalt_registered, ite_true]

private theorem uniformWord : (toFieldWord.symm <$> ($ᵗ FieldWord)) =ᵈ ($ᵗ Word48) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro p
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_equiv toFieldWord.symm p

private theorem scalarSample_law :
    ((bbsScalarView <$> ($ᵗ FieldWord)) >>= targetFromScalar) =ᵈ
      (some <$> ($ᵗ Word48)) := by
  have he : ((bbsScalarView <$> ($ᵗ FieldWord)) >>= targetFromScalar) =
      (fun w => some (toFieldWord.symm w)) <$> (((residueOf <$> ($ᵗ FieldWord)) >>= liftScalar)) := by
    rw [map_bind, bind_map_left, bind_map_left]
    apply bind_congr
    intro w
    have small : bbsScalarView w < bbsScalarOrder := (residueOf w).isLt
    rw [targetFromScalar, dite_eq_left small]
    rfl
  rw [he]
  refine (EvalDistEq.map liftScalar_exact _).trans ?_
  simpa only [Functor.map_map, Function.comp_def] using EvalDistEq.map uniformWord some

/-- The first visit to a native root uses a uniform digest and independent
suffix. The scalar, transfer, and field sites use the native 384-bit sampling
law. Each port's fresh target is uniform, with no bias charged twice. -/
private noncomputable def fresh {limbs reps : Nat} : Need limbs reps → ProbComp (Option Word48)
  | .coins => some <$> ($ᵗ Word48)
  | .derive _ => (fun w => some (toFieldWord.symm w)) <$> ($ᵗ FieldWord)
  | .root _ => ($ᵗ BindingDigest) >>= fun digest => some <$> addSuffix digest
  | .scalar _ => (bbsScalarView <$> ($ᵗ FieldWord)) >>= targetFromScalar

private theorem fresh_law {limbs reps : Nat} (request : Need limbs reps) :
    fresh request =ᵈ (some <$> ($ᵗ Word48)) := by
  cases request with
  | coins => rfl
  | scalar key => exact scalarSample_law
  | derive key =>
    simpa only [fresh, Functor.map_map, Function.comp_def] using EvalDistEq.map uniformWord some
  | root key =>
    simp only [fresh, addSuffix, SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure, Functor.map_map]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    rfl

/-- First-read law of the native target ports. The other two handlers are
arbitrary because obtaining a target never calls the signer or the inner digest. -/
noncomputable def nativeFirstRead {limbs reps : Nat}
    (inner : ByteArray → ProbComp BindingDigest)
    (signer : ByteArray → ProbComp (Option (Signing.Signature P256Scalar))) :
    QueryImpl (InnerDigestNative.Source limbs reps) ProbComp
  | .inl (.inl (.inl (.inl n))) => unifSpec.query n
  | .inl (.inl (.inl (.inr msg))) => inner msg
  | .inl (.inl (.inr _)) => $ᵗ BindingDigest
  | .inl (.inr msg) => signer msg
  | .inr (.inl _) => bbsScalarView <$> ($ᵗ FieldWord)
  | .inr (.inr _) => $ᵗ FieldWord

private theorem firstRead_lift {limbs reps : Nat} {A : Type}
    (inner : ByteArray → ProbComp BindingDigest) (signer : ByteArray → ProbComp (Option (Signing.Signature P256Scalar)))
    (coins : ProbComp A) :
    simulateQ (nativeFirstRead (limbs := limbs) (reps := reps) inner signer)
      (liftComp coins (InnerDigestNative.Source limbs reps)) = coins := by
  induction coins using OracleComp.inductionOn with
  | pure o => simp
  | query_bind n next ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, ih]
    rfl

theorem targetFromNative_fresh {limbs reps : Nat} (site : Site limbs reps)
    (inner : ByteArray → ProbComp BindingDigest) (signer : ByteArray → ProbComp (Option (Signing.Signature P256Scalar))) :
    simulateQ (nativeFirstRead inner signer) (targetFromNative site) =ᵈ (some <$> ($ᵗ Word48)) := by
  refine EvalDistEq.trans ?_ (fresh_law (need site))
  unfold targetFromNative
  generalize need site = request
  cases request with
  | coins => rw [firstRead_lift]; rfl
  | scalar key =>
    simp only [simulateQ_bind, simulateQ_spec_query, firstRead_lift, nativeFirstRead, fresh]
    rfl
  | root key =>
    simp only [simulateQ_bind, simulateQ_spec_query, firstRead_lift, nativeFirstRead, fresh]
    rfl
  | derive key =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, nativeFirstRead, fresh,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl

end DeviceBinding.SharedShaReplay.JointRouter
