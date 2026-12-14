-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.IssuerDomainReplay
import DeviceBinding.VerifierReadTrace
import DeviceBinding.SharedShaReplayNative
import DeviceBinding.RegisteredSchemaXmd

/-! # One scalar replay on the four-entry public tables

The selected cell is the first output block of XMD, after the b0 seed.
A replay recomputes the dependent second address by the public rule.
All calls, including direct calls at the same bytes, see the updated value.
-/

namespace DeviceBinding.SharedShaReplay.FourEntry
open OracleComp OracleSpec SharedShaXmd AuxiliaryCommon AuxiliaryXmd

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

abbrev PublicSHA := ByteArray → BindingDigest
abbrev PublicShake := ByteArray → Prefix128

def cell (H : PublicSHA) (i : Fin 3) (text : ByteArray) : ByteArray :=
  firstAddress H text (mixedScalarDST i)

def changeFirst (H : PublicSHA) (i : Fin 3) (text : ByteArray) (value : BindingDigest) : PublicSHA :=
  Function.update H (cell H i text) value

private theorem update_trace {A : Type} (H : PublicSHA) (G : PublicShake)
    (key : ByteArray) (value : BindingDigest) (P : OracleComp VerifierReads A)
    (unread : ∀ q ∈ verifierReadTrace H G P, q.1 ≠ .inl key) :
    verifierReadTrace (Function.update H key value) G P = verifierReadTrace H G P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t next ih =>
    rw [verifierReadTrace, tableQueryLog_query_bind] at unread
    have same : verifierReadAnswer (Function.update H key value) G t = verifierReadAnswer H G t := by
      have ne : t ≠ .inl key := unread _ List.mem_cons_self
      cases t with
      | inl k => exact Function.update_of_ne (show k ≠ key from fun e => ne (congrArg Sum.inl e)) ..
      | inr k => rfl
    simp only [verifierReadTrace, tableQueryLog_query_bind, same]
    exact congrArg (List.cons _) (ih _ (fun q h => unread q (List.mem_cons_of_mem _ h)))

/-- An exact prefix criterion, including prior and repeated raw calls.
The pre-fork result and the entire chronological trace agree if and only
if the old value is retained or that cell has not yet been read. -/
theorem prefix_iff {A : Type} (H : PublicSHA) (G : PublicShake)
    (key : ByteArray) (value : BindingDigest) (P : OracleComp VerifierReads A) :
    (verifierReadTrace (Function.update H key value) G P = verifierReadTrace H G P ∧
     evalVerifierReads (Function.update H key value) G P = evalVerifierReads H G P) ↔
      H key = value ∨ ∀ q ∈ verifierReadTrace H G P, q.1 ≠ .inl key := by
  constructor
  · intro ok
    by_cases h : H key = value
    · exact .inl h
    right
    rintro ⟨index,reply⟩ found eq
    change index = .inl key at eq
    subst index
    have orig := verifierReadTrace_responses H G P _ found
    have replay := verifierReadTrace_responses (Function.update H key value) G P _
      (show _ ∈ verifierReadTrace (Function.update H key value) G P by rw [ok.1]; exact found)
    have he : H key = Function.update H key value key := orig.symm.trans replay
    exact h (by simpa using he)
  · rintro (rfl | fresh)
    · simp
    have trace := update_trace H G key value P fresh
    refine ⟨trace, evalVerifierReads_eq_of_trace H _ G G P ?_⟩
    intro q found
    exact (verifierReadTrace_responses _ G P q (trace.symm ▸ found)).symm

private theorem scalar_width (i : Fin 3) : (mixedScalarDST i).size < 256 ∧
    34 + (mixedScalarDST i).size ≤ 108 ∧ 34 + (mixedScalarDST i).size ≠ 102 := by
  fin_cases i <;> decide

theorem scalarReplay_recomputed (H : PublicSHA) (i : Fin 3) (text : ByteArray) (w : BindingDigest) :
    let new := changeFirst H i text w
    let dst := mixedScalarDST i
    new (cell H i text) = w ∧
    new (b0Key text dst) = H (b0Key text dst) ∧
    simulateQ (Signing.Table.fixed new) (expand text dst) =
      pure (output w (H (blockKey ((H (b0Key text dst)).val ^^^ w.val) 2 dst))) := by
  intro new dst
  refine ⟨Function.update_self .., Function.update_of_ne (b0Key_ne_blockKey text dst _ 1) .., ?_⟩
  rw [expand_fixed]
  exact congrArg pure (first_update H text dst w)

private theorem other_tag (H : PublicSHA) (i : Fin 3) (text : ByteArray) (w : BindingDigest)
    (msg dst : ByteArray) (width : dst.size < 256) (ne : dst.size ≠ (mixedScalarDST i).size) :
    fixedExpand (changeFirst H i text w) msg dst = fixedExpand H msg dst := by
  have b0 := b0Key_ne_blockKey_normalized msg dst (mixedScalarDST i)
    (H (b0Key text (mixedScalarDST i))).val 1 width (scalar_width i).1
  have blocks (seed : Nat) (round : UInt8) :
      blockKey seed round dst ≠ cell H i text := by
    intro eq
    have lengths := congrArg ByteArray.size eq
    simp only [cell, firstAddress, blockKey_size] at lengths
    exact ne (Nat.add_left_cancel lengths)
  change b0Key msg dst ≠ cell H i text at b0
  simp only [fixedExpand, changeFirst, Function.update_of_ne b0, Function.update_of_ne (blocks _ _)]

theorem scalarReplay_other (H : PublicSHA) (i j : Fin 3) (ne : j ≠ i)
    (text msg : ByteArray) (w : BindingDigest) :
    fixedExpand (changeFirst H i text w) msg (mixedScalarDST j) = fixedExpand H msg (mixedScalarDST j) :=
  other_tag H i text w msg _ (scalar_width j).1
    (by revert ne; fin_cases j <;> fin_cases i <;> decide)

theorem scalarReplay_domain (H : PublicSHA) (i : Fin 3) (text msg : ByteArray) (w : BindingDigest) :
    fixedExpand (changeFirst H i text w) msg issuerDomainTag = fixedExpand H msg issuerDomainTag :=
  other_tag H i text w msg _ (by decide) (by fin_cases i <;> decide)

theorem scalarReplay_schema (H : PublicSHA) (i : Fin 3) (text key : ByteArray) (w : BindingDigest)
    (tail : (AcceptedTranscript.octets key).getLast? = some 0) :
    changeFirst H i text w key = H key := by
  have sz : 0 < (mixedScalarDST i).size ∧ (mixedScalarDST i).size < 256 := by fin_cases i <;> decide
  exact Function.update_of_ne ((registeredSchema_ne_xmd_keys key text _ tail sz).2 _ _).symm ..

private theorem field_kept (H : PublicSHA) (i : Fin 3) (text : ByteArray) (w : BindingDigest)
    (j : Fin 3) (payload : ByteArray) :
    fixedExpand (changeFirst H i text w) payload (deviceFieldDST j) =
      fixedExpand H payload (deviceFieldDST j) :=
  other_tag H i text w payload _ (by fin_cases j <;> decide)
    (by fin_cases i <;> fin_cases j <;> decide)

private theorem derivation_kept (H : PublicSHA) (G : PublicShake) (i : Fin 3) (text : ByteArray)
    (w root : BindingDigest) {limbs reps : Nat} (a : DeviceDerivationAddress limbs reps) :
    fixedDerivation (changeFirst H i text w) G (derivationAddress root a) =
      fixedDerivation H G (derivationAddress root a) := by
  rcases a with ⟨j,t⟩ | (⟨⟩ | (⟨⟩ | (⟨⟩ | idx)))
  · have ne : transferAddress root j t ≠ cell H i text := by
      intro eq
      have sizes := congrArg ByteArray.size eq
      simp only [cell, firstAddress, blockKey_size, transferAddress_size] at sizes
      exact (scalar_width i).2.2 sizes.symm
    simp only [derivationAddress, fixedDerivation, changeFirst, Function.update_of_ne ne]
  · simp only [derivationAddress, fixedDerivation, field_kept]
  · simp only [derivationAddress, fixedDerivation, field_kept]
  · rfl
  · simp only [derivationAddress, fixedDerivation, field_kept]

theorem scalarReplay_device (H : PublicSHA) (G : PublicShake) (i : Fin 3) (text : ByteArray)
    (w : BindingDigest) (p : Profile) (limbs reps bits : Nat) (fit : bits ≤ 384)
    (key : LogicalDeviceKey) (long : 108 < key.1.size) :
    let new := changeFirst H i text w
    new key.1 = H key.1 ∧ fixedRoot new key = fixedRoot H key ∧
      fixedDeviceAnswer new G p limbs reps bits fit key =
        fixedDeviceAnswer H G p limbs reps bits fit key := by
  intro new
  have preserve (k : ByteArray) (large : 108 < k.size) : new k = H k := by
    refine Function.update_of_ne ?_ ..
    intro eq
    rw [eq, cell, firstAddress, blockKey_size] at large
    exact (Nat.not_lt.mpr (scalar_width i).2.1) large
  have root : fixedRoot new key = fixedRoot H key := by
    simp only [fixedRoot, preserve key.1 long]
    exact preserve _ (lt_of_lt_of_le (by decide : 108 < 113) (bindingAddress_size_lower _ _))
  refine ⟨preserve _ long, root, ?_⟩
  simp only [fixedDeviceAnswer, root]
  have same : fixedVerifierWords new G p limbs reps (fixedRoot H key) =
      fixedVerifierWords H G p limbs reps (fixedRoot H key) := by
    funext a
    rcases a with ⟨j,t⟩ | (⟨⟩ | (⟨⟩ | (⟨⟩ | k))) <;> cases p <;>
      simp only [fixedVerifierWords, new, derivation_kept]
  rw [same]

theorem registeredMessage_long (statement nonce holderNonce : ByteArray) (size : nonce.size = 32) :
    108 < (deviceMessageAddress statement nonce holderNonce).size := by
  rw [deviceMessageAddress_size, size]
  omega

/-- Two distinct inputs at one scalar role can share the selected replay
cell exactly when their b0 digests collide. No injectivity of SHA is assumed. -/
theorem same_cell_iff (H : PublicSHA) (i : Fin 3) (text msg : ByteArray) :
    cell H i text = cell H i msg ↔
      H (b0Key text (mixedScalarDST i)) = H (b0Key msg (mixedScalarDST i)) := by
  exact (blockKey_digest_injective 1 (mixedScalarDST i)).eq_iff

/-- The selected scalar is computed from its actual first block and
dependent second block. At most the BLS residue fibre can leave it unchanged. -/
theorem scalarReplay_fiber (H : PublicSHA) (i : Fin 3) (text : ByteArray) (target : Nat) :
    (Finset.univ.filter fun w : BindingDigest =>
      bbsScalarView (toFieldWord (fixedExpand (changeFirst H i text w) text (mixedScalarDST i))) =
        target).card ≤ bbsFiberBound := by
  simp only [changeFirst, cell, first_update]
  exact first_bbs_fiber _ target

end DeviceBinding.SharedShaReplay.FourEntry
