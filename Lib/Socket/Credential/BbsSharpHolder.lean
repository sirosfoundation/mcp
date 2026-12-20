-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpFrame

/-!
The holder proof of Figure 7 is a second, independent compatible pair.
It recovers the scalar for the blinded holder point. The validity pair supplies
the blinding scalar r. The same public statement carries both pairs.
-/

namespace Socket.Credential.BbsSharp

open Star

variable {F G Nonce : Type} [Field F] [AddCommGroup G] [Module F G]
  (s : Statement F G Nonce)

structure HolderProof (F : Type) where
  challenge : F
  response : F

def holderMap : F →ₗ[F] G where
  toFun t := t • s.g
  map_add' a b := by simp only [add_smul]
  map_smul' t a := by simp only [smul_eq_mul, mul_smul, RingHom.id_apply]

def holderFirst (p : HolderProof F) : G :=
  holderMap s p.response - p.challenge • s.holderBlind

def holderCompact [DecidableEq G] (_s : Statement F G Nonce) :
    CompactFS (Statement F G Nonce) (HolderProof F) G F where
  checks s _ := decide (s.g ≠ 0)
  firstMsg s := holderFirst s
  chal _ p := p.challenge

def holderRead (a b : HolderProof F) : F :=
  (a.challenge - b.challenge)⁻¹ * (a.response - b.response)

theorem holder_pair [DecidableEq G] (a b : HolderProof F)
    (h : (holderCompact s).TranscriptPair s a b) :
    holderRead a b • s.g = s.holderBlind := by
  simpa [holderRead, holderMap, holderCompact] using
    Socket.Credential.PS.reconstruct_pair (holderMap s) s.holderBlind
      h.2.2.2 h.2.2.1

def honestHolder (skBlind alpha c : F) : HolderProof F :=
  ⟨c, alpha + c * skBlind⟩

theorem honest_holder_first (skBlind alpha c : F)
    (link : skBlind • s.g = s.holderBlind) :
    holderFirst s (honestHolder skBlind alpha c) = alpha • s.g := by
  simpa [holderFirst, honestHolder, holderMap, Socket.Credential.PS.reconstruct] using
    Socket.Credential.PS.reconstruct_honest (holderMap s) s.holderBlind
      skBlind link alpha c

theorem holder_unblinded [DecidableEq G] (w : Fin 6 → F)
    (a b : HolderProof F) (h : (holderCompact s).TranscriptPair s a b) :
    holderPoint s w = (holderRead a b - w 4) • s.g := by
  rw [sub_smul, holder_pair s a b h]
  rfl

/-- The two pairs together recover a keyed credential on the unblinded
holder point and an opening to the authenticated attribute. -/
theorem combined [DecidableEq G] (x : F)
    (a b : Proof F) (ha : (compact s).TranscriptPair s a b)
    (u v : HolderProof F) (hu : (holderCompact s).TranscriptPair s u v)
    (issuer : s.B = x • s.A)
    (r1_nonzero : (read a b) 1 ≠ 0) (r3_nonzero : (read a b) 2 ≠ 0) :
    ValidOpening s (read a b) ∧
    KeyedCredential s x (read a b) ∧
    recoveredCredential s (read a b) ≠ 0 ∧
    holderPoint s (read a b) = (holderRead u v - (read a b) 4) • s.g := by
  exact ⟨extracted_opening s a b ha,
    keyed_credential s x a b ha issuer r1_nonzero,
    credential_nonzero s a b ha r1_nonzero r3_nonzero,
    holder_unblinded s (read a b) u v hu⟩

section Example

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem example_holder_pair :
    (holderCompact toy).TranscriptPair toy (honestHolder (5 : F11) 2 0)
      (honestHolder (5 : F11) 2 1) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact (honest_holder_first toy 5 2 0 (by decide)).trans
    (honest_holder_first toy 5 2 1 (by decide)).symm

theorem example_combined :
    ValidOpening toy
        (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) ∧
    KeyedCredential toy 2
        (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) ∧
    recoveredCredential toy
        (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) ≠ 0 ∧
    holderPoint toy
        (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) =
      (holderRead (honestHolder (5 : F11) 2 0) (honestHolder (5 : F11) 2 1) -
        (read (honestProof toyWitness toyMask 0)
          (honestProof toyWitness toyMask 1)) 4) • toy.g := by
  apply combined toy 2 _ _ example_pair _ _ example_holder_pair (by decide)
  · norm_num [read, honestProof, toyWitness, toyMask]
    decide
  · norm_num [read, honestProof, toyWitness, toyMask]
    decide

end Example

end Socket.Credential.BbsSharp
