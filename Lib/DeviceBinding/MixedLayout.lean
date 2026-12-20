-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Defs
import Mathlib.Tactic.FinCases

/-! # Multiplicity of the four challenge addresses in a mixed presentation

This layout has one BBS proof and one instance of each of the date-range,
pseudonym and device plugins. It counts calls at the profile's hash-to-scalar
and device binding-hash interfaces. The ACL2 book `a7/device-binding/mixed-addresses`
checks these addresses against the four procedures. Repeated entries of the
same plugin and primitive SHA-256 calls inside hash-to-scalar have distinct
proof obligations. The address theorem is independent of the challenge type
and of the data returned by local witness extractors. -/

namespace DeviceBinding
open Star

/-- An interface call carries its actual arguments. -/
inductive PresentationHashAddress where
  | hashToScalar (dst payload : ByteArray)
  | sha256 (payload : ByteArray)
  deriving DecidableEq

private def bbsDST := "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_H2G_HM2S_S2S_COM_DIS_ETSI_PROOF_V1_H2S_".toUTF8
private def dateDST := "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge-h2s".toUTF8
private def nymDST := "ETSI-TS-119-476-2/BBS-CD/1/pseudonym/challenge-h2s".toUTF8

/-- The order is core, date, pseudonym, device. -/
def mixedAddress (i : Fin 4) (payload : ByteArray) : PresentationHashAddress :=
  match i with
  | 0 => .hashToScalar bbsDST payload
  | 1 => .hashToScalar dateDST payload
  | 2 => .hashToScalar nymDST payload
  | 3 => .sha256 payload

/-- The registered DST of each of the three hash-to-scalar slots. -/
def mixedScalarDST : Fin 3 → ByteArray :=
  Fin.cases bbsDST (Fin.cases dateDST (fun _ => nymDST))

theorem mixedAddress_scalar (i : Fin 3) (payload : ByteArray) :
    mixedAddress i.castSucc payload = .hashToScalar (mixedScalarDST i) payload := by
  fin_cases i <;> rfl

/-- Classify a call using only its primitive and actual DST. -/
private def addressSlot : PresentationHashAddress → Option (Fin 4)
  | .sha256 _ => some 3
  | .hashToScalar dst _ =>
    if dst = bbsDST then some 0 else if dst = dateDST then some 1
    else if dst = nymDST then some 2 else none

private theorem slotOf_mixedAddress (i : Fin 4) (payload : ByteArray) :
    addressSlot (mixedAddress i payload) = some i := by
  fin_cases i <;> rfl

/-- Two slots with a common input to the four profile hash interfaces have the same index. -/
theorem mixedAddress_identifies_slot (i j : Fin 4) (a b : ByteArray)
    (h : mixedAddress i a = mixedAddress j b) : i = j :=
  Option.some.inj ((slotOf_mixedAddress i a).symm.trans
    ((congrArg addressSlot h).trans (slotOf_mixedAddress j b)))

/-- For settings that query these four addresses, the socket multiplicity is one.
The correspondence concerns hash inputs actually emitted from prover outputs. -/
theorem mixedHashMultOne {Stmt Proof Commit : Fin 4 → Type} {Chal Out : Type}
    (S : StarSetting 4 Stmt Proof Commit PresentationHashAddress Chal Out)
    (payload : Fin 4 → Out → ByteArray)
    (hquery : ∀ i o, S.hashOf i o = mixedAddress i (payload i o)) : HashMult S 1 := by
  intro address
  refine (Set.ncard_le_one).mpr ?_
  rintro i ⟨o, hi⟩ j ⟨o', hj⟩
  exact mixedAddress_identifies_slot i j _ _ ((hquery i o).symm.trans
    (hi.trans (hj.symm.trans (hquery j o'))))

end DeviceBinding
