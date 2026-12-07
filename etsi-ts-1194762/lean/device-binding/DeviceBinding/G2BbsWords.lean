-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsCore

/-! # Exact CD-5 bytes of the honest full-vector response -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy

variable {U N : Nat}

/-- CD-5 places three fixed responses before all hidden-message responses. -/
private def responses (z : Masks BLSScalar U N) (i : Fin (3 + U)) : BLSScalar :=
  if _h0 : i.val = 0 then z.1 else if _h1 : i.val = 1 then z.2.1 else if _h2 : i.val = 2 then z.2.2.1
  else z.2.2.2.1 ⟨i.val - 3, by omega⟩

def bbsWords (points : Fin N → BlsG1) (a : Announcements BlsG1 N)
    (c : BLSScalar) (z : Masks BLSScalar U N) : BbsProofWords U N :=
  ⟨![a.Abar, a.Bbar, a.D], responses z, frameBbsPointWords points, points,
    Fin.lastCases c z.2.2.2.2⟩

theorem bbsWords_native (points : Fin N → BlsG1) (a : Announcements BlsG1 N)
    (c : BLSScalar) (z : Masks BLSScalar U N) :
    (bbsWords points a c z).nativeProof = responseProof c z := by
  unfold BbsProofWords.nativeProof responseProof bbsWords
  congr 1
  · apply congrArg List.ofFn
    funext j
    simp [responses, show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega]
  · simp
  · simp

theorem bbsWords_canonical (v : Statement BLSScalar BlsG1 BlsG2 U N)
    (a : Announcements BlsG1 N) (c : BLSScalar) (z : Masks BLSScalar U N)
    (valid : ValidResponse v a c z) : (bbsWords v.commitments a c z).Canonical := by
  obtain ⟨ha,hb,hd,hC,hc,he,h1,h3,hm,hs⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro j
    fin_cases j
    · exact fun eq => ha (Subtype.ext eq)
    · exact fun eq => hb (Subtype.ext eq)
    · exact fun eq => hd (Subtype.ext eq)
  · intro j
    change responses z j ≠ 0
    unfold responses
    split_ifs <;> first | exact he | exact h1 | exact h3 | exact hm _
  · intro j eq
    exact hC j (Subtype.ext eq)
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [bbsWords] using hc
    · simpa [bbsWords] using hs i

/-- The nonzero filter of the holder suffices to read back every response
and its challenge at the length determined from the registered disclosures. -/
theorem read_honest_bbs {L disclosed : Nat}
    (v : Statement BLSScalar BlsG1 BlsG2 (L - disclosed) N)
    (a : Announcements BlsG1 N) (c : BLSScalar) (z : Masks BLSScalar (L - disclosed) N)
    (valid : ValidResponse v a c z) (shape : disclosed ≤ L) (count : N ≤ L - disclosed)
    (width : L ≤ 128) :
    (readBbsProofWords L disclosed N (bbsWords v.commitments a c z).frame).map
      BbsProofWords.nativeProof = some (responseProof c z) := by
  rw [readBbsProofWords_frame _ shape count width (bbsWords_canonical v a c z valid)]
  exact congrArg some (bbsWords_native v.commitments a c z)

end DeviceBinding.AcceptedTranscript.G2
