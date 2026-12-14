-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourLoss
import DeviceBinding.SharedShaFieldReader
import DeviceBinding.SharedShaReplayTarget

/-! The three physical SHA address families for one device field role.
PA rounds share the two block families. Their distinct B0 frames carry
the round index. No assumption on equality of SHA replies is needed. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour.FieldCells
open OracleComp OracleSpec SharedShaXmd
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

abbrev Table := BindingDigest → BindingDigest
abbrev Triple := Table × Table × Table
abbrev Slot := BindingDigest ⊕ BindingDigest ⊕ BindingDigest

def b0 (r : FieldRole) (w : BindingDigest) : ByteArray :=
  b0Key (r.target w).2 (deviceFieldDST r.tag)

def block (r : FieldRole) (round : UInt8) (seed : BindingDigest) : ByteArray :=
  blockKey seed.val round (deviceFieldDST r.tag)

def physical (r : FieldRole) : Slot → ByteArray :=
  Sum.elim (b0 r) (Sum.elim (block r 1) (block r 2))

def pull (r : FieldRole) (H : PublicSHA) : Triple :=
  (H ∘ b0 r, H ∘ block r 1, H ∘ block r 2)

def xorWord (s v : BindingDigest) : BindingDigest :=
  ⟨s.val ^^^ v.val, Nat.xor_lt_two_pow s.isLt v.isLt⟩

/-- B2 is indexed by the XOR of the seed and the B1 reply. Repeated
seeds or repeated XOR addresses reuse the very same table entries. -/
def word (t : Triple) (w : BindingDigest) : FieldWord :=
  let s := t.1 w
  let v := t.2.1 s
  toFieldWord (output v (t.2.2 (xorWord s v)))

theorem b0_distinct {r r' : FieldRole} {w w' : BindingDigest}
    (same : b0 r w = b0 r' w') : w = w' ∧ r = r' := by
  have targets := Option.some.inj ((FieldRole.registered_b0 w r).symm.trans
    ((congrArg readAuthenticationB0 same).trans (FieldRole.registered_b0 w' r')))
  exact Prod.mk.inj (FieldRole.target_injective (a₁ := (w,r)) (a₂ := (w',r')) targets)

theorem b0_injective (r : FieldRole) : Function.Injective (b0 r) :=
  fun _ _ h => (b0_distinct h).1

theorem block_injective (r : FieldRole) (round : UInt8) : Function.Injective (block r round) :=
  blockKey_digest_injective _ _

/-- Across roles the PA rounds can share the same DST, but a fixed
role has three injective, pairwise disjoint physical address families. -/
theorem physical_injective (r : FieldRole) : Function.Injective (physical r) := by
  rintro (d | (d | d)) (e | (e | e)) h
  · exact congrArg Sum.inl (b0_injective r h)
  · exact (b0Key_ne_blockKey _ _ _ _ h).elim
  · exact (b0Key_ne_blockKey _ _ _ _ h).elim
  · exact (b0Key_ne_blockKey _ _ _ _ h.symm).elim
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (block_injective r 1 h)
  · exact (blockKeys_round_ne _ _ _ _ h).elim
  · exact (b0Key_ne_blockKey _ _ _ _ h.symm).elim
  · exact (blockKeys_round_ne _ _ _ _ h.symm).elim
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (block_injective r 2 h)

private theorem known (r : FieldRole) : deviceFieldDST r.tag ∈ publicXmdTags := by
  exact List.mem_append_right _ (List.mem_map.mpr ⟨r.tag, by simp, rfl⟩)

theorem physical_ne_binding (r : FieldRole) (i : Slot) (d : BindingDigest) (tail : DeviceBindingTailBytes) :
    physical r i ≠ bindingAddress d tail := by
  rcases i with w | (s | s)
  · exact (bindingAddress_ne_b0 _ _ _ _).symm
  · exact (binding_not_xmd_block _ _ _ _ _ (known r)).symm
  · exact (binding_not_xmd_block _ _ _ _ _ (known r)).symm

theorem pull_ext (r : FieldRole) {H G : PublicSHA} (same : ∀ i, H (physical r i) = G (physical r i)) :
    pull r H = pull r G :=
  Prod.ext (funext fun w => same (.inl w)) (Prod.ext (funext fun s => same (.inr (.inl s)))
    (funext fun s => same (.inr (.inr s))))

theorem pull_substitute (r : FieldRole) (H : PublicSHA) (k : LogicalDeviceKey) (w : BindingDigest) :
    pull r (substitute H k w) = pull r H := by
  apply pull_ext
  intro i
  exact Function.update_of_ne (physical_ne_binding r i _ _) _ _

theorem fixed_word (r : FieldRole) (H : PublicSHA) (w : BindingDigest) :
    toFieldWord (fixedExpand H (r.target w).2 (r.target w).1) = word (pull r H) w := rfl

theorem substituted_word (r : FieldRole) (H : PublicSHA) (k : LogicalDeviceKey) (w root : BindingDigest) :
    toFieldWord (fixedExpand (substitute H k w) (r.target root).2 (r.target root).1) =
      word (pull r H) root := by
  rw [fixed_word, pull_substitute]

/-- A binding pivot leaves every raw verifier derivation unchanged
at any fixed root, including the transfer and SHAKE addresses. -/
theorem derivation_kept (H : PublicSHA) (G : PublicShake) (k : LogicalDeviceKey) (w root : BindingDigest)
    {limbs reps : Nat} (a : DeviceDerivationAddress limbs reps) :
    fixedDerivation (substitute H k w) G (derivationAddress root a) =
      fixedDerivation H G (derivationAddress root a) := by
  rcases a with ⟨j,t⟩ | (⟨⟩ | (⟨⟩ | (⟨⟩ | idx)))
  · have ne : transferAddress root j t ≠ preimage H k := (bindingAddress_ne_transferAddress _ _ _ _ _).symm
    simp only [derivationAddress, fixedDerivation, substitute, Function.update_of_ne ne]
  · exact substituted_word .onCurve H k w root
  · exact substituted_word .link H k w root
  · rfl
  · exact substituted_word (.pa idx) H k w root

theorem verifier_kept (H : PublicSHA) (G : PublicShake) (k : LogicalDeviceKey) (w root : BindingDigest)
    (p : Profile) (limbs reps : Nat) :
    fixedVerifierWords (substitute H k w) G p limbs reps root = fixedVerifierWords H G p limbs reps root := by
  funext a
  rcases a with ⟨j,t⟩ | (⟨⟩ | (⟨⟩ | (⟨⟩ | idx))) <;> cases p <;>
    simp only [fixedVerifierWords, derivation_kept]

/-- All the same public derivation cells are used at the replacement
root. The retained physical message and its framed tail are unchanged. -/
theorem reply_at (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    reply cfg (substitute H x.key w) x.key =
      (projectDeviceTuple cfg.profile cfg.limbs cfg.reps cfg.bits cfg.fits
        (w, fixedVerifierWords H cfg.shake cfg.profile cfg.limbs cfg.reps w)).2 := by
  simp only [reply, fixedDeviceAnswer, substitute_root, verifier_kept]

theorem onCurve_original (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) :
    (reply cfg H k).onCurve = word (pull .onCurve H) (fixedRoot H k) := rfl

theorem link_original (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) :
    (reply cfg H k).link = word (pull .link H) (fixedRoot H k) := rfl

theorem onCurve (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    (reply cfg (substitute H x.key w) x.key).onCurve = word (pull .onCurve H) w := by
  rw [reply_at]
  rfl

theorem link (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    (reply cfg (substitute H x.key w) x.key).link = word (pull .link H) w := by
  rw [reply_at]
  rfl

theorem pa (cfg : DeviceConfig) (sep : cfg.profile = .separatePA) (H : PublicSHA) (x : DeviceFrame)
    (w : BindingDigest) (i : SMRound) :
    paChallenge (reply cfg (substitute H x.key w) x.key) i = fieldChallenge (word (pull (.pa i) H) w) := by
  rw [reply_at]
  cases cfg with
  | mk shake profile limbs reps bits fit =>
    change profile = .separatePA at sep
    subst profile
    rfl

theorem word_challenge (t : Triple) (w : BindingDigest) :
    fieldChallenge (word t w) =
      let s := t.1 w
      let v := t.2.1 s
      (v.val * 2 ^ 128 + (t.2.2 (xorWord s v)).val / 2 ^ 128) % coordinatePrime := by
  simp only [word,fieldChallenge,toFieldWord_output_val]

theorem physical_ne_scalar (r : FieldRole) (i : Slot) (j : Fin 3) (d : BindingDigest) :
    physical r i ≠ blockKey d.val 1 (mixedScalarDST j) := by
  have narrow (i : Fin 3) : (deviceFieldDST i).size < 256 := by fin_cases i <;> decide
  have apart (i : Fin 3) : (deviceFieldDST i).size ≠ (mixedScalarDST j).size := by
    fin_cases i <;> fin_cases j <;> decide
  rcases i with w | (s | s)
  · exact b0Key_ne_blockKey_normalized _ _ _ _ _ (narrow _) (by fin_cases j <;> decide)
  · intro eq
    change blockKey s.val 1 (deviceFieldDST r.tag) = blockKey d.val 1 (mixedScalarDST j) at eq
    have size := congrArg ByteArray.size eq
    rw [blockKey_size, blockKey_size] at size
    exact apart _ (Nat.add_left_cancel size)
  · exact (blockKeys_round_ne _ _ _ _).symm

/-- All three field families lie outside the scalar-first and binding
coordinates of the physical four-entry schedule. The identity holds
pointwise even when the schedule's words are chosen adaptively. -/
theorem pull_sha {b n : Nat} (r : FieldRole) (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) :
    pull r (sha C number outside c) = pull r outside := by
  apply pull_ext
  intro i
  unfold sha
  split
  · rfl
  · rename_i j h
    have eq := (located C number _ j).mp h
    unfold address at eq
    cases index : number.symm j with
    | inl p =>
      rw [index] at eq
      exact (physical_ne_scalar r i p.1 p.2 eq).elim
    | inr l =>
      rw [index] at eq
      obtain ⟨d,t,formed⟩ := C.formed l
      exact (physical_ne_binding r i d t (eq.trans formed)).elim

/-- The selected message, the scalar-family replies and all binding
entries may depend on the sampled table. Only the outside field cells
matter to the on-curve function over every replacement root. -/
theorem onCurve_sha {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (cfg : DeviceConfig) (x : DeviceFrame) :
    (fun w => fieldChallenge (reply cfg (substitute (sha C number outside c) x.key w) x.key).onCurve) =
      fun w => fieldChallenge (word (pull .onCurve outside) w) := by
  funext w
  rw [onCurve, pull_sha]

theorem link_sha {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (cfg : DeviceConfig) (x : DeviceFrame) :
    (fun w => fieldChallenge (reply cfg (substitute (sha C number outside c) x.key w) x.key).link) =
      fun w => fieldChallenge (word (pull .link outside) w) := by
  funext w
  rw [link, pull_sha]

theorem pa_sha {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (cfg : DeviceConfig) (sep : cfg.profile = .separatePA)
    (x : DeviceFrame) (i : SMRound) :
    (fun w => paChallenge (reply cfg (substitute (sha C number outside c) x.key w) x.key) i) =
      fun w => fieldChallenge (word (pull (.pa i) outside) w) := by
  funext w
  rw [pa cfg sep, pull_sha]

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour.FieldCells
