-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Data.Fin.Basic

/-! # Challenges used by the A.7.2 device-binding verifier

The model starts after the tagged hash calls of A.7.2.8. Each field word is
the OS2IP of the 48-byte expand_message output before reduction. Transfer
entries are grouped by limb and repetition. Each bit of the 16-byte SM_BITS
output is used for one scalar-multiplication round. The shared-bit profile
has no separate point-addition challenge word. This module defines the pairs
needed for extraction; it makes no independence assumption about the hashes.
-/

@[expose] public section

namespace DeviceBinding

inductive Profile where
  | sharedBit
  | separatePA
  deriving DecidableEq

/-- Order of the Tom-256 group, also the P-256 coordinate-field modulus. -/
def coordinatePrime : Nat :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

abbrev SMRound := Fin 128
abbrev FieldWord := Fin (2 ^ 384)

/-- Independent point-addition words are present only in the separate-PA encoding. -/
def PAWords : Profile → Type
  | .sharedBit => Unit
  | .separatePA => SMRound → FieldWord

/-- Values obtained by parsing the derivations for one binding digest. A transfer
challenge already represents the first b_c bits of its indexed SHA-256 output. -/
structure ChallengeWords (profile : Profile) (limbs reps challengeBits : Nat) where
  transfer : Fin limbs → Fin reps → Fin (2 ^ challengeBits)
  onCurve : FieldWord
  link : FieldWord
  smBit : SMRound → Bool
  pa : PAWords profile

/-- OS2IP(expand_message(..., 48)) mod p, as in A.7.2.2. -/
def fieldChallenge (w : FieldWord) : Nat := w.val % coordinatePrime

def paChallenge {l n bits : Nat} : {p : Profile} →
    ChallengeWords p l n bits → SMRound → Nat
  | .sharedBit, c, i => if c.smBit i then 1 else 0
  | .separatePA, c, i => fieldChallenge (c.pa i)

/-- A different transfer challenge in at least one repetition of each limb. -/
def TransferForks {p : Profile} {l n bits : Nat}
    (c c' : ChallengeWords p l n bits) : Prop :=
  ∀ j, ∃ t, c.transfer j t ≠ c'.transfer j t

/-- The two transcripts open different sides of one SM round and supply
different field challenges to that very round's PAVerify call. -/
def SMFork {p : Profile} {l n bits : Nat}
    (c c' : ChallengeWords p l n bits) : Prop :=
  ∃ i, c.smBit i ≠ c'.smBit i ∧ paChallenge c i ≠ paChallenge c' i

/-- Sufficient challenge conditions for the local extraction lemmas. They
are distinct from the existence of openings or an ECDSA witness. -/
def Compatible {p : Profile} {l n bits : Nat}
    (c c' : ChallengeWords p l n bits) : Prop :=
  fieldChallenge c.onCurve ≠ fieldChallenge c'.onCurve ∧
  fieldChallenge c.link ≠ fieldChallenge c'.link ∧
  TransferForks c c' ∧ SMFork c c'

theorem sharedBit_smFork_iff {l n bits : Nat} (c c' : ChallengeWords .sharedBit l n bits) :
    SMFork c c' ↔ c.smBit ≠ c'.smBit := by
  constructor
  · rintro ⟨i, hi, _⟩ h
    exact hi (congrFun h i)
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, c.smBit i ≠ c'.smBit i := by
      by_contra! h'
      exact h (funext h')
    refine ⟨i, hi, ?_⟩
    unfold paChallenge
    cases a : c.smBit i <;> cases b : c'.smBit i <;> simp_all

theorem separatePA_smFork_iff {l n bits : Nat} (c c' : ChallengeWords .separatePA l n bits) :
    SMFork c c' ↔ ∃ i, c.smBit i ≠ c'.smBit i ∧
      fieldChallenge (c.pa i) ≠ fieldChallenge (c'.pa i) := Iff.rfl

theorem compatible_irrefl {p : Profile} {l n bits : Nat} (c : ChallengeWords p l n bits) :
    ¬ Compatible c c := fun h => h.1 rfl

theorem compatible_symm {p : Profile} {l n bits : Nat} (c c' : ChallengeWords p l n bits)
    (h : Compatible c c') : Compatible c' c := by
  obtain ⟨oc, lk, tr, i, bit, pa⟩ := h
  exact ⟨Ne.symm oc, Ne.symm lk, fun j => (tr j).imp fun _ h' => Ne.symm h',
    i, Ne.symm bit, Ne.symm pa⟩

end DeviceBinding
