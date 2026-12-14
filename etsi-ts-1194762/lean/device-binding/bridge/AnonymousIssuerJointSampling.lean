-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointScan
import RegisteredSchemaRouter
import AnonymousIssuerDomainMass

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {honest controlled : Nat} {Nonce State : Type}
variable (root : BbsEphRequest limbs N L)

def publicReads : OracleComp Raw Parameters := do
  let k := bytes (configuredDomainPayload root)
  let t := issuerDomainTag
  let name ← raw (registeredSchemaAddress root.scope.issuerSchema)
  let b0 ← raw (b0Key k t)
  let b1 ← raw (blockKey b0.val 1 t)
  let b2 ← raw (blockKey (b0.val ^^^ b1.val) 2 t)
  pure ⟨name,(bbsScalarView (toFieldWord (output b1 b2)) : BLSScalar)⟩

theorem publicReads_fixed (H : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed H) (publicReads root) = pure (atTable root H) := by
  simp only [publicReads,raw,simulateQ_bind,simulateQ_spec_query,Signing.Table.fixed,pure_bind,simulateQ_pure]
  rfl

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

def fromWords (name : BindingDigest) (pair : BindingDigest × BindingDigest) : Parameters :=
  ⟨name,(bbsScalarView (toFieldWord (output pair.1 pair.2)) : BLSScalar)⟩

/-- Only the *marginal* law of setup replies. The execution following them
uses the cache with all four real addresses populated. The XMD seed may
coincide with another reply. No distinctness of the digest values is assumed. -/
theorem publicReads_law (last : root.scope.issuerSchema.getLast? = some 0) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicReads root) (fun _ => none) =ᵈ
      (do let d ← $ᵗ BindingDigest
          fromWords d <$> ($ᵗ (BindingDigest × BindingDigest))) := by
  let msg := bytes (configuredDomainPayload root)
  let dst := issuerDomainTag
  let name := registeredSchemaAddress root.scope.issuerSchema
  have sep := registeredSchema_ne_xmd_keys name msg dst
    (registeredSchemaAddress_tail root.scope.issuerSchema last) (by decide)
  rw [publicReads,raw_next _ _ rfl]
  apply _root_.EvalDistEq.bind_right
  intro d
  let t1 : SharedShaXmd.Cache := Function.update (fun _ => none) name (some d)
  let k0 := b0Key msg dst
  have fresh0 : t1 k0 = none := Function.update_of_ne sep.1 _ _
  rw [raw_next _ _ fresh0]
  refine (EvalDistEq.bind_congr_of_support _ (fun b0 _ => ?_)).trans
    (OracleComp.EvalDistEq.bind_const ($ᵗ BindingDigest) _)
  let t2 := Function.update t1 k0 (some b0)
  let k1 := blockKey b0.val 1 dst
  have fresh1 : t2 k1 = none := by
    rw [show t2 = Function.update t1 k0 (some b0) from rfl,Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm]
    exact Function.update_of_ne (sep.2 _ _) _ _
  rw [raw_next _ _ fresh1,SampleableType.uniformSample_prod_eq_bind,map_bind]
  apply _root_.EvalDistEq.bind_right
  intro b1
  let t3 := Function.update t2 k1 (some b1)
  let k2 := blockKey (b0.val ^^^ b1.val) 2 dst
  have fresh2 : t3 k2 = none := by
    rw [show t3 = Function.update t2 k1 (some b1) from rfl,Function.update_of_ne (blockKeys_round_ne _ _ _ _).symm]
    rw [show t2 = Function.update t1 k0 (some b0) from rfl,Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm]
    exact Function.update_of_ne (sep.2 _ _) _ _
  rw [raw_next _ _ fresh2]
  simp only [map_bind,map_pure,Signing.Table.run,simulateQ_pure,StateT.run_pure]
  exact EvalDistEq.rfl

private theorem sampled_mass {F : Type} [Field F] [Fintype F] (a : {x : F // x ≠ 0}) :
    Pr{let b ← Signing.sampleSigningKey F}[b = a] = ((Fintype.card F - 1 : Nat) : ENNReal)⁻¹ := by
  let _ : Nonempty {x : F // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  let _ := SampleableType.ofFintype {x : F // x ≠ 0}
  have card : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  have h := SampleableType.prEvent_uniformSample_eq_singleton a
  rw [card] at h
  exact h

theorem duplicate_le :
    Pr{let keys ← sampleHonestKeys 2}[(keys 0).val = (keys 1).val] ≤
      ((p256Order - 1 : Nat) : ENNReal)⁻¹ := by
  rw [sampleHonestKeys]
  apply prEvent_bind_le_of_forall_le
  intro alice
  simp only [sampleHonestKeys,pure_bind,bind_assoc]
  rw [bind_pure_comp,prEvent_map]
  change Pr{let bob ← Signing.sampleSigningKey P256Scalar}[alice.val = bob.val] ≤ _
  simp_rw [show ∀ bob : EnrollmentSecret, alice.val = bob.val ↔ bob = alice from
    fun _ => eq_comm.trans Subtype.ext_iff.symm]
  have hh := sampled_mass alice
  have count : Fintype.card P256Scalar = p256Order := ZMod.card _
  rw [count] at hh
  exact le_of_eq hh


variable (p : Profile) (select : Parameters → Session L limbs N honest controlled Nonce State)
variable [SampleableType Nonce]

/-- Challenger-side instrumentation only. Keys are not passed to the reader,
selector or prover. They allow duplicate-registration and issuance accounting. -/
noncomputable def traced : ProbComp ((Fin honest → EnrollmentSecret) × View select) := do
  let keys ← sampleHonestKeys honest
  Prod.mk keys <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) (Prod.fst <$>
    MultiUser.run keys (single p root select (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)

theorem traced_original : Prod.snd <$> traced root p select = original p root select := by
  simp only [traced,original,map_bind,Functor.map_map,Function.comp_def]
  apply bind_congr
  intro keys
  exact id_map _

private theorem raw_project (keys : Fin honest → EnrollmentSecret) :
    (fun z => z.1.1) <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (MultiUser.run keys (single p root select (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)
      =ᵈ Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicReads root) (fun _ => none) := by
  have move {A B : Type} (f : A → B) (q : OracleComp Raw A) :
      f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) q (fun _ => none) =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (f <$> q) (fun _ => none) := by
    simp only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
  rw [move]
  apply rawRun_law
  intro H
  rw [simulateQ_map,publicReads_fixed]
  change _ <$> DigestSigning.fixedRun H keys _ _ =ᵈ _
  rw [single,fixedBind,prefixReads_fixed,pure_bind]
  simp only [DigestSigning.fixedRun,MultiUser.run,simulateQ_map,StateT.run_map,Functor.map_map]
  exact OracleComp.EvalDistEq.map_const _ _

theorem traced_setup : (fun z => (z.1,z.2.1)) <$> traced root p select =ᵈ
    (do let keys ← sampleHonestKeys honest
        Prod.mk keys <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicReads root) (fun _ => none)) := by
  unfold traced
  rw [map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  have law := (raw_project root p select keys).map (Prod.mk keys)
  simp only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map] at law ⊢
  exact law

end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
