-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcl2Target
import OriginalEphPhysical

namespace DeviceBinding.AcceptedTranscript.RecordedEphRows.OriginalAcl2

open SharedShaReplay.AuxiliaryCommon
abbrev V := Acl2ExportValue

private def words (xs : List V) : V := xs.foldr Acl2ExportValue.cons .nil

private def readList {α : Type} (f : V → Option α) : V → Option (List α)
  | .nil => some []
  | .cons x rest => do return (← f x) :: (← readList f rest)
  | _ => none

private theorem readList_words {α : Type} (f : V → Option α) (put : α → V)
    (inv : ∀ a, f (put a) = some a) (xs : List α) :
    readList f (words (xs.map put)) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (do return (← f (put a)) :: (← readList f (words (xs.map put)))) = some (a::xs)
    rw [inv, ih]
    rfl

private def nat : V → Option Nat
  | .integer (.ofNat n) => some n
  | _ => none

private def putNat (n : Nat) : V := .integer (.ofNat n)

private def pair {α β : Type} (ra : V → Option α) (rb : V → Option β) : V → Option (α × β)
  | .cons a (.cons b .nil) => do return (← ra a, ← rb b)
  | _ => none

private def putPair {α β : Type} (pa : α → V) (pb : β → V) (x : α × β) : V :=
  words [pa x.1, pb x.2]

private theorem pair_inverse {α β : Type} {ra : V → Option α} {rb : V → Option β}
    {pa : α → V} {pb : β → V} (ha : ∀ a, ra (pa a) = some a)
    (hb : ∀ b, rb (pb b) = some b) (x : α × β) :
    pair ra rb (putPair pa pb x) = some x := by simp [pair, words, putPair, ha, hb]

/-- A.7.2 uses the keyword :identity or a proper two-element (x y) list. -/
def point : V → Option RawTom
  | .symbol name => if name = ":identity" then some none else none
  | v => (pair nat nat v).map some

def putPoint : RawTom → V
  | none => .symbol ":identity"
  | some (x,y) => putPair putNat putNat (x,y)

@[simp] theorem point_inverse (p : RawTom) : point (putPoint p) = some p := by
  cases p with
  | none => rfl
  | some p => obtain ⟨x,y⟩ := p; rfl

private def pa : V → Option PA
  | .cons u (.cons equations .nil) => do
    return ⟨← point u, ← readList (pair point point) equations⟩
  | _ => none

private def putPA (p : PA) : V :=
  words [putPoint p.u1, words (p.equations.map (putPair putPoint putPoint))]

private theorem pa_inverse (p : PA) : pa (putPA p) = some p := by
  cases p with
  | mk u es =>
    change (do return PA.mk (← point (putPoint u)) (← readList _ (words (es.map (putPair putPoint putPoint))))) = _
    rw [point_inverse, readList_words _ _ (pair_inverse point_inverse point_inverse)]
    rfl

/-- BLS operands are interpreted by the fixed E1 realization, including identity,
    since an intermediate linear combination is allowed to be zero. -/
private def transfer (bls : V → Option BlsG1) : V → Option Transfer
  | .cons z (.cons c (.cons low (.cons high (.cons limit (.cons b (.cons t .nil)))))) => do
    return ⟨← nat z, ← nat c, ← nat low, ← nat high, ← nat limit,
      ← pair bls bls b, ← pair point point t⟩
  | _ => none

private def putTransfer (put : BlsG1 → V) (t : Transfer) : V :=
  words [putNat t.z, putNat t.challenge, putNat t.lower, putNat t.upper,
    putNat t.challengeBound, putPair put put t.bls, putPair putPoint putPoint t.tom]

private theorem transfer_inverse {read : V → Option BlsG1} {put : BlsG1 → V}
    (inv : ∀ p, read (put p) = some p) (t : Transfer) :
    transfer read (putTransfer put t) = some t := by
  cases t
  simp [transfer, putTransfer, words, nat, putNat, pair_inverse inv inv,
    pair_inverse point_inverse point_inverse]

private def readOpening : V → Option (Option (EphEquality (RawTom × RawTom)))
  | .nil => some none
  | v => (pair (pair point point) (pair point point) v).map some

private def putOpening : Option (EphEquality (RawTom × RawTom)) → V
  | none => .nil
  | some p => putPair (putPair putPoint putPoint) (putPair putPoint putPoint) p

private theorem opening_inverse (v : Option (EphEquality (RawTom × RawTom))) :
    readOpening (putOpening v) = some v := by
  cases v with
  | none => rfl
  | some p =>
    change (pair _ _ (putPair _ _ p)).map some = some (some p)
    rw [pair_inverse (pair_inverse point_inverse point_inverse) (pair_inverse point_inverse point_inverse)]
    rfl

private def sm : V → Option SM
  | .cons alpha (.cons bit (.cons o (.cons e .nil))) => do
    return ⟨← nat alpha, ← nat bit, ← readOpening o, ← pa e⟩
  | _ => none

private def putSM (x : SM) : V :=
  words [putNat x.alpha, putNat x.bit, putOpening x.opening, putPA x.pa]

private theorem sm_inverse (x : SM) : sm (putSM x) = some x := by
  cases x
  simp [sm, putSM, words, nat, putNat, pa_inverse, opening_inverse]

/-- Preserve the first (P-256 scale) column of every source SM row together
    with its same-index comparison. Both rows are needed by public readback. -/
structure Columns where
  link : PA
  transfers : List Transfer
  curve : List (EphEquality RawTom)
  rounds : List (RawTom × SM)

def Columns.comparisons (c : Columns) : Export :=
  ⟨c.link, c.transfers, c.curve, c.rounds.map Prod.snd⟩

private def putField (name : String) (value : V) : V := .cons (.symbol name) value

/-- Four actual :eph columns; other export fields are immaterial to this projection. -/
def Columns.put (bls : BlsG1 → V) (c : Columns) : V :=
  words [putField ":link" (putPA c.link), putField ":transfer" (words (c.transfers.map (putTransfer bls))),
    putField ":curve" (words (c.curve.map (putPair putPoint putPoint))),
    putField ":sm" (words (c.rounds.map (putPair putPoint putSM)))]

def readColumns (bls : V → Option BlsG1) (eph : V) : Option Columns := do
  let link ← eph.field ":link" >>= pa
  let ts ← eph.field ":transfer" >>= readList (transfer bls)
  let curve ← eph.field ":curve" >>= readList (pair point point)
  let rounds ← eph.field ":sm" >>= readList (pair point sm)
  return ⟨link, ts, curve, rounds⟩

private theorem readColumns_of_fields {read : V → Option BlsG1} {eph : V} {l t c s : V}
    (hl : eph.field ":link" = some l) (ht : eph.field ":transfer" = some t)
    (hc : eph.field ":curve" = some c) (hs : eph.field ":sm" = some s)
    (out : Columns) (pl : pa l = some out.link)
    (pt : readList (transfer read) t = some out.transfers)
    (pc : readList (pair point point) c = some out.curve)
    (ps : readList (pair point sm) s = some out.rounds) : readColumns read eph = some out := by
  simp [readColumns, hl, ht, hc, hs, pl, pt, pc, ps]

/-- The four-column source representation preserves every operand, order and
    length, including curve identities and failed SM openings. -/
theorem readColumns_inverse {read : V → Option BlsG1} {put : BlsG1 → V}
    (inv : ∀ p, read (put p) = some p) (c : Columns) : readColumns read (c.put put) = some c := by
  apply readColumns_of_fields (out := c) (hl := rfl) (ht := rfl) (hc := rfl) (hs := rfl)
  · exact pa_inverse _
  · exact readList_words _ _ (transfer_inverse inv) _
  · exact readList_words _ _ (pair_inverse point_inverse point_inverse) _
  · exact readList_words _ _ (pair_inverse point_inverse sm_inverse) _

/-- The actual full exporter keeps several other fields around these four.
Only the first match for each source keyword affects the projection. -/
theorem readColumns_congr (read : V → Option BlsG1) {s t : V}
    (link : s.field ":link" = t.field ":link") (transferRows : s.field ":transfer" = t.field ":transfer")
    (curve : s.field ":curve" = t.field ":curve") (rounds : s.field ":sm" = t.field ":sm") :
    readColumns read s = readColumns read t := by
  simp only [readColumns, link, transferRows, curve, rounds]

/-- At the full source record, the existing registered comparison reader takes
the rows under the original :eph field. It checks lengths, affine-point
admission and the original identity markers before producing indexed rows. -/
def readComparisons (bls : V → Option BlsG1) (record : V) (limbs reps : Nat) :
    Option (EphSourceComparisons BlsG1 TomSource.Point limbs reps) := do
  let eph ← record.field ":eph"
  let c ← readColumns bls eph
  c.comparisons.read limbs reps

theorem readComparisons_original {read : V → Option BlsG1} {put : BlsG1 → V}
    (inv : ∀ p, read (put p) = some p) {record eph : V} (field : record.field ":eph" = some eph)
    (c : Columns) (limbs reps : Nat)
    (link : eph.field ":link" = (c.put put).field ":link")
    (transferRows : eph.field ":transfer" = (c.put put).field ":transfer")
    (curve : eph.field ":curve" = (c.put put).field ":curve")
    (rounds : eph.field ":sm" = (c.put put).field ":sm") :
    readComparisons read record limbs reps = c.comparisons.read limbs reps := by
  rw [readComparisons, field]
  change (readColumns read eph).bind (fun x => x.comparisons.read limbs reps) = _
  rw [readColumns_congr read link transferRows curve rounds, readColumns_inverse inv]
  rfl

end DeviceBinding.AcceptedTranscript.RecordedEphRows.OriginalAcl2

#print axioms DeviceBinding.AcceptedTranscript.RecordedEphRows.OriginalAcl2.readColumns_inverse

#print axioms DeviceBinding.AcceptedTranscript.RecordedEphRows.OriginalAcl2.readComparisons_original
