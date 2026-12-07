-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsCore
import DeviceBinding.G2ScalarSlots

/-! # One issued message vector and one set of private openings for the honest holder -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy Socket

variable {L N U : Nat}

/-- The checked public layout, in signed index order. -/
structure IndexPlan (req : BbsPortRequest L N) (shown : Fin L → Bool) (U : Nat) where
  hidden : Fin U → Fin L
  enumeration : List.ofFn hidden = (List.finRange L).filter (fun j => !(shown j))
  committedPos : Fin N → Fin U
  committed : ∀ b, req.indexes b = hidden (committedPos b)
  ordered : (List.ofFn fun b => (req.indexes b).val).Pairwise (· < ·)
  bound : L ≤ 2 ^ 64 - 2
  count : N ≤ U

structure HolderInputs (L N : Nat) where
  core : CoreOpenings L N
  shown : Fin L → Bool
  domain : BLSScalar
  bp₂ : BlsG2
  pk : BlsG2

namespace HolderInputs

variable (h : HolderInputs L N) (req : BbsPortRequest L N) (p : IndexPlan req h.shown U)

def disclosed (j : Fin L) : Option BLSScalar := if h.shown j then some (h.core.messages j) else none

def fields (a : Announcements BlsG1 N) : BbsPortStatement L N :=
  ⟨h.disclosed, a.Abar, a.Bbar, a.D, h.core.points req.pedersen, h.domain⟩

private def publicPart : BlsG1 :=
  req.generators.P1 + h.domain • req.generators.Q1 +
    ∑ i, (h.disclosed i).getD 0 • req.generators.H i

def statement : Statement BLSScalar BlsG1 BlsG2 U N :=
  ⟨publicPart h req, req.generators.H ∘ p.hidden, req.pedersen, h.core.points req.pedersen,
    p.committedPos, h.bp₂, h.pk⟩

def witness (A : BlsG1) (e : BLSScalar) : Witness BLSScalar BlsG1 U N :=
  ⟨A, e, h.core.messages ∘ p.hidden, h.core.blindings⟩

private theorem zipFn {α β : Type} {n : Nat} (a : Fin n → α) (b : Fin n → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zip]

private theorem hiddenIndices (a : Announcements BlsG1 N) :
    Agm.Bbs.undisc ((fields h req a).native req) = List.ofFn fun i => (p.hidden i).val := by
  have eq := congrArg (List.map Fin.val) p.enumeration
  simp only [List.map_ofFn, Function.comp_def] at eq
  rw [eq]
  unfold Agm.Bbs.undisc
  simp only [fields, BbsPortStatement.native, List.length_ofFn]
  have enumVal : (List.finRange L).map Fin.val = List.range L := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [← enumVal]
  rw [List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro i hi
  simp [disclosed, i.isLt]
  cases h.shown i <;> rfl

/-- All public positions and generators agree with the registered verifier for
every first message, before any oracle query. -/
def layout (a : Announcements BlsG1 N) :
    BbsLayout req (fields h req a) (statement h req p) := by
  have enum := hiddenIndices h req p a
  refine ⟨p.hidden, enum, ?_, p.committed, fun _ => rfl, ?_, rfl, rfl, p.ordered,
    p.bound, p.count, ?_⟩
  · intro b
    change (Agm.Bbs.undisc _).idxOf (req.indexes b).val = (p.committedPos b).val
    rw [p.committed b]
    have index : (Agm.Bbs.undisc ((fields h req a).native req))[(p.committedPos b).val]? =
        some (p.hidden (p.committedPos b)).val := by simp [enum]
    have lt : (p.committedPos b).val < (Agm.Bbs.undisc ((fields h req a).native req)).length := by simp [enum]
    have same := List.getElem?_eq_getElem lt
    rw [same] at index
    rw [← Option.some.inj index]
    exact (Agm.Bbs.undisc_nodup _).idxOf_getElem _ _
  · simp [statement, publicPart, Agm.Bbs.Bv, fields, BbsPortStatement.native,
      zipFn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  · have card : U ≤ L := by
      have eq := congrArg List.length p.enumeration
      simp only [List.length_ofFn] at eq
      rw [eq]
      simpa only [List.length_finRange] using List.length_filter_le (fun j => !(h.shown j)) (List.finRange L)
    exact (p.count.trans card).trans p.bound

/-- Splitting out disclosed values preserves the signed group element. -/
theorem signedPoint_eq (A : BlsG1) (e : BLSScalar) :
    signedPoint (statement h req p) (witness h req p A e) =
      Socket.Bm req.generators h.domain h.core.messages := by
  let f (i : Fin L) := h.core.messages i • req.generators.H i
  have hidden : (∑ i, f (p.hidden i)) = ∑ i, if !(h.shown i) then f i else 0 := by
    calc
      _ = ((List.ofFn p.hidden).map f).sum := by simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
      _ = (((List.finRange L).filter (fun j => !(h.shown j))).map f).sum := by rw [p.enumeration]
      _ = _ := by rw [Agm.sum_map_filter]; simp [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  change req.generators.P1 + h.domain • req.generators.Q1 +
    (∑ i, (h.disclosed i).getD 0 • req.generators.H i) + (∑ i, f (p.hidden i)) = _
  rw [hidden, add_assoc, ← Finset.sum_add_distrib]
  unfold Socket.Bm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases hs : h.shown i <;> simp [disclosed, hs, f]

/-- A valid signature, the registered key and the wallet's original openings
supply the complete BBS witness consumed by the honest prover. -/
theorem related (x e : BLSScalar) (A : BlsG1) (sig : Socket.SigEq req.generators h.domain x h.core.messages A e)
    (key : x • h.bp₂ = h.pk) (hnx : x ≠ 0) (hne : e ≠ 0)
    (hm : Socket.Bm req.generators h.domain h.core.messages ≠ 0)
    (signedPositions : h.core.signedIndex = req.indexes) :
    Related (statement h req p) x (witness h req p A e) := by
  refine ⟨⟨sig.1, hne, hnx, ?_, ?_, key⟩, ?_⟩
  · rwa [signedPoint_eq]
  · rw [signedPoint_eq]; exact sig.2
  · intro b
    change h.core.points req.pedersen b = h.core.messages (p.hidden (p.committedPos b)) • req.pedersen.Y0 +
        h.core.blindings b • req.pedersen.Y1
    rw [← p.committed, ← signedPositions]
    rfl

end HolderInputs
end DeviceBinding.AcceptedTranscript.G2
