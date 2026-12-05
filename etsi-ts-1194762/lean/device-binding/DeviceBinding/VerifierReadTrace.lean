-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledReadVerifier
import DeviceBinding.SharedShaDirectReader
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd

def verifierReadAnswer (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (q : VerifierReads.Domain) → VerifierReads.Range q
  | .inl key => sha key
  | .inr key => shake key

/-- The actual public reads, in order, including repeated calls and
calls whose addresses depend on earlier replies. -/
def verifierReadTrace {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) : VerifierReads.QueryLog :=
  tableQueryLog P (verifierReadAnswer sha shake)

theorem verifierReadTrace_responses {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    ∀ q ∈ verifierReadTrace sha shake P, q.2 = verifierReadAnswer sha shake q.1 := by
  induction P using OracleComp.inductionOn with
  | pure a => simp [verifierReadTrace]
  | query_bind t next ih =>
    rw [verifierReadTrace, tableQueryLog_query_bind]
    intro q found
    rcases List.mem_cons.mp found with rfl | found
    · rfl
    · exact ih (verifierReadAnswer sha shake t) q found

/-- A partial interpreter can replay the actual path by supplying just its
recorded answers. A miss or disagreement outside the path has no effect. -/
theorem verifierReadTrace_replay {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) (replay : QueryImpl VerifierReads Option)
    (agrees : ∀ q ∈ verifierReadTrace sha shake P, replay q.1 = some q.2) :
    simulateQ replay P = some (evalVerifierReads sha shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    rw [verifierReadTrace, tableQueryLog_query_bind] at agrees
    have first := agrees ⟨t, verifierReadAnswer sha shake t⟩ (List.mem_cons_self)
    simp only [simulateQ_bind, simulateQ_spec_query, first]
    have rest := ih (verifierReadAnswer sha shake t) (fun q found => agrees q (List.mem_cons_of_mem _ found))
    change simulateQ replay (next (verifierReadAnswer sha shake t)) = _
    rw [rest]
    cases t <;> simp [evalVerifierReads, verifierReadAnswer, simulateQ_bind]

/-- Previously queried entries may be retained and all other entries may
vary. Agreement on the chronological trace suffices for deterministic replay. -/
theorem evalVerifierReads_eq_of_trace {A : Type} (sha sha' : ByteArray → BindingDigest)
    (shake shake' : ByteArray → Prefix128) (P : OracleComp VerifierReads A)
    (agrees : ∀ q ∈ verifierReadTrace sha shake P, verifierReadAnswer sha' shake' q.1 = q.2) :
    evalVerifierReads sha' shake' P = evalVerifierReads sha shake P := by
  have replay (P : OracleComp VerifierReads A) :
      simulateQ (r := Option) (fun q => some (verifierReadAnswer sha' shake' q)) P =
        some (evalVerifierReads sha' shake' P) := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind t next ih =>
      cases t with
      | inl key =>
        simpa [evalVerifierReads, verifierReadAnswer, simulateQ_bind] using ih (sha' key)
      | inr key =>
        simpa [evalVerifierReads, verifierReadAnswer, simulateQ_bind] using ih (shake' key)
  exact Option.some.inj ((replay P).symm.trans
    (verifierReadTrace_replay sha shake P (fun q => some (verifierReadAnswer sha' shake' q))
      (fun q h => congrArg some (agrees q h))))

abbrev VerifierReplyAlist := List (List UInt8 × List UInt8)

/-- The two public tables as ACL2 first-match alists. -/
structure VerifierReadAlists where
  sha : VerifierReplyAlist
  shake : VerifierReplyAlist

private def shaReadOctets (key : ByteArray) (word : BindingDigest) : List UInt8 × List UInt8 :=
  (key.data.toList, (be 32 word.val).data.toList)

private def shakeReadOctets (key : ByteArray) (word : Prefix128) : List UInt8 × List UInt8 :=
  (key.data.toList, (be 16 word.val).data.toList.reverse)

/-- The chronological byte log with SHA on the left and SHAKE on the right.
SHA words use big-endian octets. SHAKE uses the octets of the little-endian bit view. -/
def verifierReadByteTrace (trace : VerifierReads.QueryLog) :
    List ((List UInt8 × List UInt8) ⊕ (List UInt8 × List UInt8)) :=
  trace.map fun
    | ⟨.inl key, word⟩ => .inl (shaReadOctets key word)
    | ⟨.inr key, word⟩ => .inr (shakeReadOctets key word)

/-- Split the trace into the two first-match byte tables for replay. -/
def verifierReadAlists (trace : VerifierReads.QueryLog) : VerifierReadAlists where
  sha := trace.filterMap fun
    | ⟨.inl key, word⟩ => some (shaReadOctets key word)
    | ⟨.inr _, _⟩ => none
  shake := trace.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr key, word⟩ => some (shakeReadOctets key word)

private def decodeReply (width : Nat) {m : Nat} (positive : 0 < m) (bytes : List UInt8) : Option (Fin m) :=
  if bytes.length = width then some ⟨readBigNat ⟨bytes.toArray⟩ % m, Nat.mod_lt _ positive⟩ else none

private def alistCache (tables : VerifierReadAlists) : VerifierReads.QueryCache :=
  ⟨fun
    | .inl key => (tables.sha.lookup key.data.toList).bind (decodeReply 32 (m := 2 ^ 256) (by decide))
    | .inr key => (tables.shake.lookup key.data.toList).bind (fun b => decodeReply 16 (m := 2 ^ 128) (by decide) b.reverse)⟩

/-- Replay the read-only verifier against first-match octet alists. A
missing key or incorrectly sized reply fails the corresponding call. -/
def replayVerifierReadAlists {A : Type} (tables : VerifierReadAlists) (P : OracleComp VerifierReads A) : Option A :=
  simulateQ (alistCache tables).toPartialImpl P

private theorem decodeReply_be (width : Nat) {m : Nat} (positive : 0 < m) (word : Fin m)
    (bound : word.val < 256 ^ width) :
    decodeReply width positive (be width word.val).data.toList = some word := by
  have size : (be width word.val).data.toList.length = width := by
    rw [Array.length_toList]
    exact be_size _ _
  unfold decodeReply
  rw [ite_eq_left size]
  apply congrArg some
  apply Fin.ext
  change readBigNat (ByteArray.mk (be width word.val).data.toList.toArray) % _ = word.val
  rw [Array.toArray_toList, show ByteArray.mk (be width word.val).data = be width word.val by rfl,
    readBigNat_be _ _ bound, Nat.mod_eq_of_lt word.isLt]

/-- Each row contains precisely the original reply bytes at its key. In
particular all duplicate keys within a port have identical reply bytes. -/
theorem verifierReadAlists_agree {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    let rows := verifierReadAlists (verifierReadTrace sha shake P)
    (∀ row ∈ rows.sha, row.2 = (be 32 (sha ⟨row.1.toArray⟩).val).data.toList) ∧
    (∀ row ∈ rows.shake, row.2 = (be 16 (shake ⟨row.1.toArray⟩).val).data.toList.reverse) := by
  intro rows
  constructor
  · intro row member
    obtain ⟨⟨query, value⟩, seen, proj⟩ := List.mem_filterMap.mp member
    have known := verifierReadTrace_responses sha shake P ⟨query, value⟩ seen
    cases query with
    | inr _ => cases proj
    | inl key =>
      have eq := Option.some.inj proj
      subst row
      simp only [verifierReadAnswer] at known
      simp only [shaReadOctets, known, Array.toArray_toList]
  · intro row member
    obtain ⟨⟨query, value⟩, seen, proj⟩ := List.mem_filterMap.mp member
    have known := verifierReadTrace_responses sha shake P ⟨query, value⟩ seen
    cases query with
    | inl _ => cases proj
    | inr key =>
      have eq := Option.some.inj proj
      subst row
      simp only [verifierReadAnswer] at known
      simp only [shakeReadOctets, known, Array.toArray_toList]

/-- Actual SHA rows have 32 reply octets and SHAKE rows have 16. -/
theorem verifierReadAlists_widths {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    let rows := verifierReadAlists (verifierReadTrace sha shake P)
    (∀ row ∈ rows.sha, row.2.length = 32) ∧ (∀ row ∈ rows.shake, row.2.length = 16) := by
  obtain ⟨shaRows, shakeRows⟩ := verifierReadAlists_agree sha shake P
  constructor
  · intro row member
    rw [shaRows row member, Array.length_toList]
    exact be_size 32 (sha ⟨row.1.toArray⟩).val
  · intro row member
    rw [shakeRows row member, List.length_reverse, Array.length_toList]
    exact be_size 16 (shake ⟨row.1.toArray⟩).val

private theorem lookup_of_agree {V : Type} (rows : List (List UInt8 × V)) (key : List UInt8) (v : V)
    (found : (key,v) ∈ rows) (agrees : ∀ w, (key,w) ∈ rows → w = v) : rows.lookup key = some v := by
  induction rows with
  | nil => simp at found
  | cons row tail ih =>
    rcases row with ⟨k,w⟩
    by_cases same : key = k
    · subst k
      rw [List.lookup_cons, beq_self_eq_true, agrees w (List.mem_cons_self)]
    · rw [List.lookup_cons]
      simp only [beq_eq_false_iff_ne.mpr same]
      rcases List.mem_cons.mp found with eq | tailFound
      · exact (same (congrArg Prod.fst eq)).elim
      · exact ih tailFound (fun w h => agrees w (List.mem_cons_of_mem _ h))

/-- Replay the original verifier using the finite actual SHA and SHAKE rows,
with the same first-hit interpretation as `assoc-equal`. -/
theorem replayVerifierReadAlists_trace {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    replayVerifierReadAlists (verifierReadAlists (verifierReadTrace sha shake P)) P =
      some (evalVerifierReads sha shake P) := by
  unfold replayVerifierReadAlists
  apply verifierReadTrace_replay
  intro q seen
  obtain ⟨shaRows, shakeRows⟩ := verifierReadAlists_agree sha shake P
  rcases q with ⟨key | key, word⟩
  · let reply := (be 32 word.val).data.toList
    let rows := (verifierReadAlists (verifierReadTrace sha shake P)).sha
    have member : (key.data.toList, reply) ∈ rows :=
      List.mem_filterMap.mpr ⟨⟨.inl key, word⟩, seen, rfl⟩
    have encoded (v : List UInt8) (here : (key.data.toList,v) ∈ rows) :
        v = (be 32 (sha ⟨key.data.toList.toArray⟩).val).data.toList :=
      shaRows (key.data.toList,v) here
    have agree (w : List UInt8) (here : (key.data.toList,w) ∈ rows) : w = reply :=
      (encoded w here).trans (encoded reply member).symm
    have cell : rows.lookup key.data.toList = some reply := lookup_of_agree rows key.data.toList reply member agree
    change (rows.lookup key.data.toList).bind (decodeReply 32 (m := 2 ^ 256) (by decide)) = some word
    rw [cell, Option.bind_some]
    exact decodeReply_be 32 (by decide) word (by simpa only [show (256 : Nat)^32 = 2^256 by decide] using word.isLt)
  · let reply := (be 16 word.val).data.toList.reverse
    let rows := (verifierReadAlists (verifierReadTrace sha shake P)).shake
    have member : (key.data.toList, reply) ∈ rows :=
      List.mem_filterMap.mpr ⟨⟨.inr key, word⟩, seen, rfl⟩
    have encoded (v : List UInt8) (here : (key.data.toList,v) ∈ rows) :
        v = (be 16 (shake ⟨key.data.toList.toArray⟩).val).data.toList.reverse :=
      shakeRows (key.data.toList,v) here
    have agree (w : List UInt8) (here : (key.data.toList,w) ∈ rows) : w = reply :=
      (encoded w here).trans (encoded reply member).symm
    have cell : rows.lookup key.data.toList = some reply := lookup_of_agree rows key.data.toList reply member agree
    change (rows.lookup key.data.toList).bind (fun b => decodeReply 16 (m := 2 ^ 128) (by decide) b.reverse) = some word
    rw [cell, Option.bind_some]
    dsimp only [reply]
    rw [List.reverse_reverse]
    exact decodeReply_be 16 (by decide) word (by simpa only [show (256 : Nat)^16 = 2^128 by decide] using word.isLt)

/-- A joint table preserves a trace if the first byte reply at each of its
recorded keys remains the same. -/
def VerifierReadAlists.Extends (joint trace : VerifierReadAlists) : Prop :=
  (∀ key reply, trace.sha.lookup key = some reply → joint.sha.lookup key = some reply) ∧
  (∀ key reply, trace.shake.lookup key = some reply → joint.shake.lookup key = some reply)

/-- Add rows from another read-only procedure to the same SHA and SHAKE
world. The left alist takes priority at keys appearing on both sides. -/
def VerifierReadAlists.append (left right : VerifierReadAlists) : VerifierReadAlists :=
  ⟨left.sha ++ right.sha, left.shake ++ right.shake⟩

theorem VerifierReadAlists.append_extends_left (left right : VerifierReadAlists) :
    (left.append right).Extends left := by
  constructor <;> intro k reply known <;> simp [VerifierReadAlists.append, List.lookup_append, known]

/-- On overlapping cells, check the exact first replies. A common table
then preserves either read-only procedure's existing finite trace. -/
theorem VerifierReadAlists.append_extends_right (left right : VerifierReadAlists)
    (sha : ∀ key leftReply rightReply,
      left.sha.lookup key = some leftReply → right.sha.lookup key = some rightReply → leftReply = rightReply)
    (shake : ∀ key leftReply rightReply,
      left.shake.lookup key = some leftReply → right.shake.lookup key = some rightReply → leftReply = rightReply) :
    (left.append right).Extends right := by
  constructor
  · intro key reply known
    rw [VerifierReadAlists.append, List.lookup_append]
    cases seen : left.sha.lookup key with
    | none => exact known
    | some a => exact congrArg some (sha key a reply seen known)
  · intro key reply known
    rw [VerifierReadAlists.append, List.lookup_append]
    cases seen : left.shake.lookup key with
    | none => exact known
    | some a => exact congrArg some (shake key a reply seen known)

/-- Successful concrete byte replay survives the addition of cells used by
another procedure on the same public tables. -/
theorem replayVerifierReadAlists_of_extends {A : Type} (P : OracleComp VerifierReads A)
    (joint trace : VerifierReadAlists) (preserves : joint.Extends trace) {a : A}
    (read : replayVerifierReadAlists trace P = some a) : replayVerifierReadAlists joint P = some a := by
  apply OracleSpec.QueryCache.simulateQ_toPartialImpl_mono (_ : alistCache trace ≤ alistCache joint) P read
  intro q v seen
  cases q with
  | inl key =>
    obtain ⟨reply, stored, decoded⟩ := Option.bind_eq_some_iff.mp seen
    change (joint.sha.lookup key.data.toList).bind _ = some v
    rw [preserves.1 _ _ stored, Option.bind_some]
    exact decoded
  | inr key =>
    obtain ⟨reply, stored, decoded⟩ := Option.bind_eq_some_iff.mp seen
    change (joint.shake.lookup key.data.toList).bind _ = some v
    rw [preserves.2 _ _ stored, Option.bind_some]
    exact decoded

/-- The selected verifier can replay on a joint finite table containing the
cells it actually read, even when the source verifier used additional cells. -/
theorem replayVerifierReadAlists_trace_of_extends {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads A) (joint : VerifierReadAlists)
    (preserves : joint.Extends (verifierReadAlists (verifierReadTrace sha shake P))) :
    replayVerifierReadAlists joint P = some (evalVerifierReads sha shake P) :=
  replayVerifierReadAlists_of_extends P joint _ preserves (replayVerifierReadAlists_trace sha shake P)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
