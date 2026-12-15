-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import PublicFieldConstructor

/-! Compare the ACL2 eleven-column CD5 projection and the native parser.
Only require the E1 codec correspondence for points in these two lists.
The source tuple already has typed scalar columns and lengths. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.CommonEvidence.PublicFields.CD5
open AcceptedTranscript
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private def items {α : Type} (f : α → Value) : List α → Value
  | [] => .nil
  | x :: xs => .cons (f x) (items f xs)

private def num (x : Nat) : Value := .integer (.ofNat x)

variable {u k : Nat}
def source (reprPoint : BlsG1 → Value) (c : BbsSourceColumns u k) : Value :=
  .cons (reprPoint c.abar) <| .cons (reprPoint c.bbar) <| .cons (reprPoint c.d) <|
  .cons (num c.ehat) <| .cons (num c.r1hat) <| .cons (num c.r3hat) <|
  .cons (items num c.hidden) <| .cons (num k) <|
  .cons (items reprPoint c.commitments) <| .cons (items num c.openings) <|
  .cons (num c.challenge) .nil

private def serialized (width : Nat) : Value → Option Octets
  | .integer (.ofNat x) => some (frameUint width x)
  | _ => none

private def flatten (f : Value → Option Octets) : Value → Option Octets
  | .nil => some []
  | .cons a rest => do return (← f a) ++ (← flatten f rest)
  | _ => none

/-- ep-cd5-wire-columns-frame on its designated input, keeping the count
and the challenge distinct. Scalar range checks belong to the native read. -/
def wireFrame (v : Value) : Option Octets := do
  let count ← serialized 8 (nth 7 v)
  let a ← (nth 0 v).readOctets
  let b ← (nth 1 v).readOctets
  let d ← (nth 2 v).readOctets
  let e ← serialized 32 (nth 3 v)
  let x ← serialized 32 (nth 4 v)
  let y ← serialized 32 (nth 5 v)
  let hidden ← flatten (serialized 32) (nth 6 v)
  let commitments ← flatten Acl2ExportValue.readOctets (nth 8 v)
  let openings ← flatten (serialized 32) (nth 9 v)
  let challenge ← serialized 32 (nth 10 v)
  return count ++ a ++ b ++ d ++ e ++ x ++ y ++ hidden ++ commitments ++ openings ++ challenge

private theorem scalars (xs : List Nat) :
    flatten (serialized 32) (items num xs) = some (xs.flatMap (frameUint 32)) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [items, flatten, ih, num, serialized]

variable (reprPoint : BlsG1 → Value) (encode : Value → Value)

private theorem e1_words (xs : List BlsG1)
    (ok : ∀ p ∈ xs, (encode (reprPoint p)).readOctets = some (serializeG1 p)) :
    flatten Acl2ExportValue.readOctets (points encode (items reprPoint xs)) =
      some (xs.flatMap serializeG1) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    have tail := ih (fun p h => ok p (List.mem_cons_of_mem _ h))
    simp [items, points, flatten, ok a List.mem_cons_self, tail]

theorem to_frame (c : BbsSourceColumns u k)
    (codec : ∀ p ∈ c.first ++ c.commitments,
      (encode (reprPoint p)).readOctets = some (serializeG1 p)) :
    wireFrame (columns encode (source reprPoint c)) = some c.frame := by
  have a := codec c.abar (by simp [BbsSourceColumns.first])
  have b := codec c.bbar (by simp [BbsSourceColumns.first])
  have d := codec c.d (by simp [BbsSourceColumns.first])
  have rest := e1_words reprPoint encode c.commitments
    (fun p hp => codec p (List.mem_append_right _ hp))
  simp only [wireFrame, columns, nth, source, a, b, d, rest, scalars, num, serialized,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, BbsSourceColumns.frame,
    BbsSourceColumns.first, BbsSourceColumns.responses, BbsSourceColumns.openingsAndChallenge,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, List.append_assoc]

/-- Parse the exact bytes computed from the portable alist. This is the
CD5 parser only. It asserts no pairing equation or credential acceptance. -/
theorem native_read {L : Nat} (disclosed : List Octets)
    (valid : OriginalAcl2Bbs.CheckedColumns (L - disclosed.length) k)
    (codec : ∀ p ∈ valid.columns.first ++ valid.columns.commitments,
      (encode (reprPoint p)).readOctets = some (serializeG1 p))
    (fits : disclosed.length ≤ L) (span : k ≤ L - disclosed.length) (width : L ≤ 128) :
    let framed := wireFrame (columns encode (source reprPoint valid.columns))
    let words := valid.columns.words.native serializeG1 id
    words.Canonical ∧ framed = some words.frame ∧
      (framed.bind (readBbsProofWords L disclosed.length k)) = some words := by
  let c := valid.columns
  have read := c.readProofWords (L := L) (credential := ⟨disclosed,c.frame⟩) rfl
    (fun p h => by simpa using List.all_eq_true.mp valid.firstGood p h)
    (fun p h => by simpa using List.all_eq_true.mp valid.commitmentsGood p h)
    (fun x h => of_decide_eq_true (List.all_eq_true.mp valid.responsesGood x h))
    (fun x h => of_decide_eq_true (List.all_eq_true.mp valid.openingsGood x h))
    fits span width
  intro framed words
  have eq : framed = some c.frame := to_frame reprPoint encode c codec
  exact ⟨read.1, eq.trans (congrArg some read.2.1.symm), by rw [eq]; exact read.2.2⟩

/-- Specialize at the literal :proof row of the staged BBS result.
Successful E1 reads at the visited points suffice to recover their
canonical octets. No global surjectivity or inverse is required. -/
theorem emitted_read {L : Nat} (disclosed : List Octets)
    (valid : OriginalAcl2Bbs.CheckedColumns (L - disclosed.length) k)
    (r : Result) (typed : get r.bbs ":proof" = source reprPoint valid.columns)
    (read : ∀ p ∈ valid.columns.first ++ valid.columns.commitments,
      OriginalAcl2Bbs.readPoint (encode (reprPoint p)) = some p)
    (fits : disclosed.length ≤ L) (span : k ≤ L - disclosed.length) (width : L ≤ 128)
    (pres nonce : ByteArray) (ctx : Octets) (cred plugin : Nat) (cache : VerifierReadAlists) :
    let b := portable encode (emit pres nonce ctx cred plugin cache (some r))
    let words := valid.columns.words.native serializeG1 id
    (wireFrame (get b ":proof")).bind (readBbsProofWords L disclosed.length k) = some words := by
  intro b words
  have row : get b ":proof" = columns encode (get r.bbs ":proof") := rfl
  rw [row,typed]
  exact (native_read reprPoint encode disclosed valid
    (fun p h => OriginalAcl2Bbs.readPoint_encoding (read p h)) fits span width).2.2

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.CommonEvidence.PublicFields.CD5
