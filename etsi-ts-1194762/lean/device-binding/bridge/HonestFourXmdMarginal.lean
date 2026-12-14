-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerReaderBoundary
import HonestFourBbsMarginal
import AnonymousIssuerDeploymentAccountability
import DeviceBinding.G9PhysicalReadback

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace HonestXmd
open SharedShaReplay.AuxiliaryTransfer
set_option exponentiation.threshold 1024
private theorem raw_next {A : Type} (table : SharedShaXmd.Cache) (k : ByteArray)
    (fresh : table k = none) (next : BindingDigest → OracleComp Raw A) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (raw k >>= next) table =
      ($ᵗ BindingDigest) >>= fun d =>
        Signing.Table.run (fun _ => $ᵗ BindingDigest) (next d) (Function.update table k (some d)) := by
  have one : runPublic (raw k) table =
      (fun d => (d, Function.update table k (some d))) <$> ($ᵗ BindingDigest) := by
    simp only [raw, runPublic, simulateQ_spec_query, Signing.Table.impl, StateT.run, fresh]
    rfl
  change (Prod.fst <$> runPublic (raw k >>= next) table) = _
  rw [rawRun_bind,one,bind_map_left,map_bind]
  rfl


private def pairSplit : BindingDigest × BindingDigest ≃ Word48 × Prefix128 :=
  let halves : BindingDigest ≃ Prefix128 × Prefix128 :=
    (finCongr (show 2 ^ 256 = (2 ^ 128) * (2 ^ 128) by rw [← Nat.pow_add])).trans finProdFinEquiv.symm
  (Equiv.prodCongr (Equiv.refl _) halves).trans (Equiv.prodAssoc _ _ _).symm

def tripleRead (msg dst : ByteArray) : OracleComp RawSHA FieldWord := do
  let b₀ ← RawSHA.query (b0Key msg dst)
  let b₁ ← RawSHA.query (blockKey b₀.val 1 dst)
  let b₂ ← RawSHA.query (blockKey (b₀.val ^^^ b₁.val) 2 dst)
  pure (toFieldWord (output b₁ b₂))

/-- The address of each of the two output blocks may depend on the
observed earlier replies. Only these three cells have to be fresh. -/
theorem first_xmd (msg dst : ByteArray) (init : SharedShaXmd.Cache)
    (b0 : init (b0Key msg dst) = none)
    (b1 : ∀ x, init (blockKey x 1 dst) = none)
    (b2 : ∀ x, init (blockKey x 2 dst) = none) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicBbsReader (tripleRead msg dst)) init =ᵈ
      ($ᵗ FieldWord) := by
  let pair := fun b : BindingDigest × BindingDigest => toFieldWord (output b.1 b.2)
  have project : pair <$> ($ᵗ (BindingDigest × BindingDigest)) =ᵈ ($ᵗ FieldWord) := by
    have projection := (uniform_projection_of_equiv pairSplit).map toFieldWord
    rw [Functor.map_map] at projection
    have split (t : BindingDigest × BindingDigest) : (pairSplit t).1 = output t.1 t.2 := by
      apply Prod.ext rfl
      apply Fin.ext
      rfl
    have back := JointRouter.uniformWord.map toFieldWord
    simp only [Functor.map_map,Equiv.apply_symm_apply] at back
    refine EvalDistEq.trans ?_ back.symm
    simpa only [Function.comp_def,split,pair] using projection
  refine EvalDistEq.trans ?_ project
  change Signing.Table.run _ (do
    let x ← raw (b0Key msg dst)
    let y ← raw (blockKey x.val 1 dst)
    let z ← raw (blockKey (x.val ^^^ y.val) 2 dst)
    pure (toFieldWord (output y z))) init =ᵈ _
  rw [raw_next _ _ b0]
  refine (EvalDistEq.bind_congr_of_support _ (fun x _ => ?_)).trans
    (OracleComp.EvalDistEq.bind_const ($ᵗ BindingDigest) _)
  let k₀ := b0Key msg dst
  let t1 := Function.update init k₀ (some x)
  let k₁ := blockKey x.val 1 dst
  have fresh1 : t1 k₁ = none :=
    (Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm _ _).trans (b1 _)
  rw [raw_next _ _ fresh1,SampleableType.uniformSample_prod_eq_bind,map_bind]
  apply _root_.EvalDistEq.bind_right
  intro y
  let t2 := Function.update t1 k₁ (some y)
  let k₂ := blockKey (x.val ^^^ y.val) 2 dst
  have fresh2 : t2 k₂ = none := by
    rw [show t2 = Function.update t1 k₁ (some y) from rfl,Function.update_of_ne (blockKeys_round_ne _ _ _ _).symm]
    rw [show t1 = Function.update init k₀ (some x) from rfl,Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm]
    exact b2 _
  rw [raw_next _ _ fresh2]
  simp only [map_bind,map_pure,Signing.Table.run,simulateQ_pure,StateT.run_pure]
  exact EvalDistEq.rfl


/-- The marginal holds for the entire public SHA table extending earlier
cells. No product-law assumption between different challenge outputs. -/
theorem first_xmd_table {limbs N : Nat} (msg dst : ByteArray) (init : SharedShaXmd.Cache)
    (b0 : init (b0Key msg dst) = none)
    (b1 : ∀ x, init (blockKey x 1 dst) = none)
    (b2 : ∀ x, init (blockKey x 2 dst) = none)
    (fits : limbs*N ≤ 65536) (K : Finset ByteArray)
    (cover : AllQueriesSatisfy (tripleRead msg dst) (· ∈ K)) :
    (fun z : BbsWorldDraw limbs N K => toFieldWord (fixedExpand
      (fun a => (init a).getD (bbsPublicFunction z a)) msg dst)) <$> ($ᵗ (BbsWorldDraw limbs N K)) =ᵈ
      ($ᵗ FieldWord) := by
  exact (bbsPublicExecution_from fits (tripleRead msg dst) K cover init).trans
    (first_xmd msg dst init b0 b1 b2)

end HonestXmd
end DeviceBinding.AnonymousEnrollment.Search.Runtime
