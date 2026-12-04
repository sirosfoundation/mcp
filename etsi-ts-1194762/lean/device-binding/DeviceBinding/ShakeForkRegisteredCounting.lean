-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkCounting
import DeviceBinding.ShakeForkRegisteredPass

/-! Apply one-word replay counting to the registered device score after the other
randomness is fixed. Canonical SM-bit byte addresses are indexed by their 256-bit
digest. All other public SHAKE addresses can be kept as a fixed separate function. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

abbrev DigestShake := BindingDigest →ₒ Prefix128
abbrev DigestWords := BindingDigest → Prefix128

def joinedShake (outside : ByteArray → Prefix128) (words : DigestWords) (raw : ByteArray) : Prefix128 :=
  match ShakeProjection.readAddress raw with
  | none => outside raw
  | some d => words d

/-- Replacing one canonical word in the finite analysis changes exactly its
actual raw byte address. This also covers prequeries through the raw SHAKE port. -/
theorem joinedShake_update (outside : ByteArray → Prefix128) (words : DigestWords)
    (d : BindingDigest) (w : Prefix128) :
    joinedShake outside (Function.update words d w) =
      Function.update (joinedShake outside words) (ShakeProjection.address d) w := by
  funext k
  by_cases eq : k = ShakeProjection.address d
  · subst k
    simp [joinedShake]
  · rw [Function.update_of_ne eq]
    unfold joinedShake
    split
    · rfl
    · rename_i e parsed
      have ne : e ≠ d := fun h => eq ((ShakeProjection.readAddress_spec _ _).mp (h ▸ parsed))
      exact Function.update_of_ne ne ..

def fixedRun {A : Type} (P : OracleComp DigestShake A) (words : DigestWords) : A :=
  simulateQ (r := Id) (fun d => pure (words d)) P

/-- The extra observation read does not require the prover to have queried
its selected address. It accounts for the verifier's own query. -/
private theorem observeHit {A : Type} (P : OracleComp DigestShake A) (root : A → BindingDigest)
    (words : DigestWords) :
    root (fixedRun P words) ∈ Counting.visitSet (P >>= fun a => DigestShake.query (root a)) words := by
  induction P using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    change root a ∈ insert (root a) ∅
    exact Finset.mem_insert_self ..
  | query_bind d next ih =>
    rw [bind_assoc]
    simp only [fixedRun, simulateQ_bind, simulateQ_spec_query]
    apply Finset.mem_insert_of_mem
    exact ih (words d)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

noncomputable def selectedRoot (shaFn : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v)
    (out : Out) : BindingDigest :=
  shaFn (bindingAddress (shaFn (innerMessage pg v out)) (BindingTail.toBytes limbs cfg.reps (parsed.tail out)))

/-- The finite ensemble uses the actual registered score, the original
output and the logical signing log. P is the conditional digest-querying
prover after fixing the other randomness. This does not posit that the two
physical runs accept, or that accepted outputs use the same address. -/
noncomputable def scoreTables (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) (P : OracleComp DigestShake (Out × SigningLog)) :
    Finset DigestWords := Finset.univ.filter fun words =>
  let z := fixedRun P words
  registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    (fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed z.1, z.2)

theorem registeredScore_oneWord_count (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) (P : OracleComp DigestShake (Out × SigningLog))
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    let acc := scoreTables (profile := profile) pg v shaFn outside GT HT valid k schemaWidth nonce parsed P
    let pick := fun words => selectedRoot pg v shaFn parsed (fixedRun P words).1
    Fintype.card Prefix128 * acc.card ^ 2 ≤
      (Fintype.card DigestWords * (q+1)) * ((∑ c ∈ acc, (Counting.alternatives acc pick c).card) + acc.card) := by
  let root := fun z : Out × SigningLog => selectedRoot pg v shaFn parsed z.1
  let witnessed := P >>= fun z => DigestShake.query (root z)
  have bounded : IsQueryBoundP witnessed (fun _ => True) (q+1) :=
    isQueryBoundP_bind budget fun z _ => by
      rw [isQueryBoundP_iff_isChargeBound]
      change PFunctor.FreeM.IsChargeBound (liftM (DigestShake.query (root z))) _ 1
      rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
      decide
  exact Counting.oneWord_program witnessed (q+1) bounded 0 _ _ fun c _ => observeHit P root c

end DeviceBinding.SharedShaReplay.ShakeFork
