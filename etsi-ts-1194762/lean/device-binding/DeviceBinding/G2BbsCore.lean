-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBbsPort
import DeviceBinding.BbsVectorPrivacy

/-! # Honest full-vector BBS responses at the registered verifier

The hidden-message enumeration and commitment positions are public data.
The same message response is used in the signature equation and every
commitment to that position. The pairing check follows from issuance. -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy

set_option maxRecDepth 8000

variable {L N U : Nat}

def responseProof (c : BLSScalar) (z : Masks BLSScalar U N) : Agm.Bbs.Proof BLSScalar :=
  ⟨z.1, z.2.1, z.2.2.1, List.ofFn z.2.2.2.1, List.ofFn z.2.2.2.2, c⟩

def firstPort (a : Announcements BlsG1 N) : BbsPortFirst N := ⟨a.T₁, a.T₂, a.openings⟩

/-- Order-preserving alignment of the hidden and committed indices for this request. -/
structure BbsLayout (req : BbsPortRequest L N) (s : BbsPortStatement L N)
    (v : Statement BLSScalar BlsG1 BlsG2 U N) where
  hidden : Fin U → Fin L
  enumeration : Agm.Bbs.undisc (s.native req) = List.ofFn (fun j => (hidden j).val)
  positions : ∀ b, Agm.Bbs.posU (s.native req) (req.indexes b).val = (v.indices b).val
  committed : ∀ b, req.indexes b = hidden (v.indices b)
  generators : ∀ j, req.generators.H (hidden j) = v.generators j
  visible : Agm.Bbs.Bv (s.native req) = v.Bv
  pedersen : req.pedersen = v.pedersen
  commitments : s.commitments = v.commitments
  ordered : (List.ofFn fun b => (req.indexes b).val).Pairwise (· < ·)
  bound : L ≤ 2 ^ 64 - 2
  count : N ≤ U
  countBound : N ≤ 2 ^ 64 - 2

private theorem zipFn {α β : Type} {n : Nat} (a : Fin n → α) (b : Fin n → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zip]

variable {req : BbsPortRequest L N} {s : BbsPortStatement L N}
variable {v : Statement BLSScalar BlsG1 BlsG2 U N}

/-- The native verifier reconstructs the vector verifier's first message,
including its complete ordered list of commitment announcements. -/
theorem nativeFirst (layout : BbsLayout req s v) (c : BLSScalar) (z : Masks BLSScalar U N) :
    Agm.Bbs.firstMsg (s.native req) (responseProof c z) =
      (firstPort (recoverFirst v s.Abar s.Bbar s.D c z)).native := by
  let t := s.native req
  have sumEq :
      (((Agm.Bbs.undisc t).zip (List.ofFn z.2.2.2.1)).map
        (fun p => p.2 • t.H.getD p.1 0)).sum = ∑ j, z.2.2.2.1 j • v.generators j := by
    rw [layout.enumeration, zipFn, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    simp [t, BbsPortStatement.native, (layout.hidden j).isLt, layout.generators]
  unfold Agm.Bbs.firstMsg
  congr 1
  · change c • Agm.Bbs.Bv (s.native req) + _ + _ = c • v.Bv + _ + _
    rw [layout.visible]
    exact congrArg (_ + ·) sumEq
  · apply List.ext_getElem (by simp [BbsPortStatement.native, firstPort])
    intro b hb hb'
    have lt : b < N := by simpa [BbsPortStatement.native] using hb
    let i : Fin N := ⟨b, lt⟩
    have idx := layout.positions i
    simp [BbsPortStatement.native, responseProof, firstPort, recoverFirst,
      lt, layout.pedersen, layout.commitments, i] at *
    simp [idx] 

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- Every honest response that passes the specified nonzero filter verifies
under the actual BBS pairing check at its input challenge. -/
theorem honestCoreAccepts (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (layout : BbsLayout req s v) (bp : pd.bp2 = v.bp₂) (pk : pd.W = v.pk)
    (w : Witness BLSScalar BlsG1 U N) (x : BLSScalar) (rel : Related v x w)
    (r : Nonzero BLSScalar × Nonzero BLSScalar) (c : BLSScalar) (mask : Masks BLSScalar U N)
    (hA : s.Abar = (first v w r mask).Abar) (hB : s.Bbar = (first v w r mask).Bbar)
    (hD : s.D = (first v w r mask).D)
    (valid : ValidResponse v (first v w r mask) c (respond w r c mask)) :
    (bbsPortFs req pd).accepts s (responseProof c (respond w r c mask)) c.val = true ∧
      bbsPortPayload req s (bbsPortFirstMsg req s (responseProof c (respond w r c mask))) =
        bbsPortPayload req s (firstPort (first v w r mask)) := by
  let a := first v w r mask
  let z := respond w r c mask
  have reconstruct := recoverFirst_respond v w x rel r c mask
  have bx : s.Bbar = x • s.Abar := hB.trans ((congrArg Announcements.Bbar reconstruct).symm.trans (by rw [hA]; rfl))
  have same : recoverFirst v s.Abar s.Bbar s.D c z = a := by
    rw [bx, hA, hD]
    exact reconstruct
  have native := (nativeFirst layout c z).trans (congrArg (fun p => (firstPort p).native) same)
  constructor
  · rw [bbsPortFs_accepts]
    change (Agm.Bbs.checks pd (s.native req) (responseProof c z) && decide (c = c)) = true
    simp only [Agm.Bbs.checks, decide_true, Bool.and_true, decide_eq_true_eq]
    obtain ⟨ha,hb,hd,hC,hc,he,h1,h3,hm,hs⟩ := valid
    refine ⟨by simp [BbsPortStatement.native], by simpa [BbsPortStatement.native] using layout.bound,
      by simpa [BbsPortStatement.native] using layout.countBound, ?_, layout.ordered, hc,
      ?_, by simp [BbsPortStatement.native], by simp [BbsPortStatement.native,responseProof], ?_,
      (by change s.Abar ≠ 0; rwa [hA]), (by change s.Bbar ≠ 0; rwa [hB]),
      (by change s.D ≠ 0; rwa [hD]), ?_, he, h1, h3, ?_, ?_, ?_⟩
    · rw [layout.enumeration]
      simpa [BbsPortStatement.native] using layout.count
    · simp [responseProof, layout.enumeration]
    · intro j hj
      change j ∈ List.ofFn (fun b => (req.indexes b).val) at hj
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hj
      rw [layout.enumeration]
      exact List.mem_ofFn.mpr ⟨v.indices b, congrArg Fin.val (layout.committed b).symm⟩
    · intro point hp
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hp
      simpa only [layout.commitments] using hC b
    · intro t h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hm i
    · intro t h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hs i
    · change pd.pair s.Abar pd.W = pd.pair s.Bbar pd.bp2
      rw [bx, bp, pk, ← rel.issuer]
      simp
  · unfold bbsPortPayload
    rw [show (bbsPortFirstMsg req s (responseProof c z)).native = _ from
      bbsPortFs_first_native req pd s (responseProof c z)]
    exact congrArg (fun f => bytes (bbsChallengePayload (s.native req) f)) native

end DeviceBinding.AcceptedTranscript.G2
