-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsPort

namespace DeviceBinding.AcceptedTranscript

/-- The nonce is carried by each output, so a scalar slot can be reused across verifier rounds. -/
abbrev PluginNonce := {xs : Octets // xs.length ≤ 64}

/-- A value of an Annex A.7.1.2 transcript field, including its length bound. -/
abbrev PluginField := {xs : Octets // xs.length < 256 ^ 4}

/-- Request fields fixed by a registered plugin entry. The digest and nonce are supplied from
    the presentation and verifier round. -/
structure ScalarPluginContext where
  index : Fin 16
  attributeName : PluginField
  params : PluginField

namespace ScalarPluginTranscript

private def label (name : String) : Octets :=
  let value := octets name.toUTF8
  frameUint 1 value.length ++ value

private def field (name : String) (value : PluginField) : Octets :=
  label name ++ frameUint 4 value.val.length ++ value.val

private def fields : List (String × PluginField) → Octets
  | [] => []
  | (name, value) :: tail => field name value ++ fields tail

private theorem field_append_inj {name : String} {a b : PluginField} {xs ys : Octets}
    (h : field name a ++ xs = field name b ++ ys) : a = b ∧ xs = ys := by
  have lengthAndValue : frameUint 4 a.val.length ++ (a.val ++ xs) =
      frameUint 4 b.val.length ++ (b.val ++ ys) := by
    apply List.append_cancel_left («as» := label name)
    simpa only [field, List.append_assoc] using h
  obtain ⟨len, value⟩ := List.append_inj lengthAndValue (by simp [frameUint_length])
  have width := congrArg unsigned len
  rw [unsigned_frameUint _ _ a.property, unsigned_frameUint _ _ b.property] at width
  obtain ⟨same, rest⟩ := List.append_inj value width
  exact ⟨Subtype.ext same, rest⟩

private theorem fields_inj {a b : List (String × PluginField)}
    (labels : a.map Prod.fst = b.map Prod.fst) (h : fields a = fields b) : a = b := by
  induction a generalizing b with
  | nil => simpa using labels
  | cons item rest ih =>
    rcases item with ⟨name, value⟩
    obtain _ | ⟨⟨otherName, otherValue⟩, otherRest⟩ := b
    · simp at labels
    simp only [List.map_cons, List.cons.injEq] at labels
    obtain ⟨rfl, names⟩ := labels
    obtain ⟨rfl, suffix⟩ := field_append_inj h
    rw [ih names suffix]

/-- Annex `Tr` for the fixed plugin challenge labels. -/
def encode (dst : String) (values : List (String × PluginField)) : ByteArray :=
  bytes (label dst ++ fields values)

/-- At fixed DST and field labels the Annex framing recovers every field. -/
theorem encode_inj (dst : String) {xs ys : List (String × PluginField)}
    (labels : xs.map Prod.fst = ys.map Prod.fst) (h : encode dst xs = encode dst ys) : xs = ys := by
  apply fields_inj labels
  apply List.append_cancel_left («as» := label dst)
  simpa [encode, octets, bytes] using congrArg octets h

def uintField (width n : Nat) (bound : width < 256 ^ 4) : PluginField :=
  ⟨frameUint width n, by simpa only [frameUint_length] using bound⟩

def nonceField (nonce : PluginNonce) : PluginField :=
  ⟨nonce.val, nonce.property.trans_lt (by decide)⟩

def pointField (p : BlsG1) : PluginField :=
  ⟨serializeG1 p, (encodeBlsG1Point_length p.val).trans_lt (by decide)⟩

def pointsField {n : Nat} (bound : n ≤ 64) (ps : Fin n → BlsG1) : PluginField :=
  ⟨frameBbsPointWords ps, by
    have length : (frameBbsPointWords ps).length = n * 48 := by
      simpa only [frameBbsPointWords, List.length_ofFn] using
        (flatMap_fixedLength serializeG1 (fun p => encodeBlsG1Point_length p.val) (List.ofFn ps))
    rw [length]
    exact (Nat.mul_le_mul_right _ bound).trans_lt (by decide)⟩

/-- Common prefix of the date-range and polynomial pseudonym challenge inputs. -/
def commonFields (id : PluginField) (ctx : ScalarPluginContext) (digest : BindingDigest) (nonce : PluginNonce) :
    List (String × PluginField) :=
  [("plugin", id), ("plugin_index", uintField 2 ctx.index.val (by decide)),
    ("attribute", ctx.attributeName), ("params", ctx.params), ("env", uintField 32 digest.val (by decide)),
    ("nonce", nonceField nonce)]

theorem digestField_inj : Function.Injective (fun d : BindingDigest => uintField 32 d.val (by decide)) := by
  intro a b eq
  have h := congrArg (fun x : PluginField => unsigned x.val) eq
  change unsigned (frameUint 32 a.val) = unsigned (frameUint 32 b.val) at h
  rw [unsigned_frameUint _ _ (a.isLt.trans_le (by decide)),
    unsigned_frameUint _ _ (b.isLt.trans_le (by decide))] at h
  exact Fin.ext h

theorem nonceField_inj : Function.Injective nonceField := fun _ _ h => Subtype.ext (congrArg (fun x : PluginField => x.val) h)

theorem pointField_inj : Function.Injective pointField := by
  intro a b h
  apply Subtype.ext
  apply encodeBlsG1Point_injective
  simpa only [pointField, serializeG1, bytes_octets] using
    congrArg (fun x : PluginField => bytes x.val) h

theorem pointsField_inj {n : Nat} (bound : n ≤ 64) : Function.Injective (pointsField (n := n) bound) := by
  intro a b eq
  have law (ps : Fin n → BlsG1) :
      readVector (fun word => readBlsG1 true (bytes word)) 48 n (frameBbsPointWords ps) = some ps := by
    refine readVector_frame serializeG1 ps (fun i => encodeBlsG1Point_length (ps i).val) ?_
    intro i
    simpa only [serializeG1, bytes_octets] using (readBlsG1_encode (ps i) (by simp : true = false → _))
  have same := congrArg (fun word : PluginField =>
    readVector (fun input => readBlsG1 true (bytes input)) 48 n word.val) eq
  exact Option.some.inj ((law a).symm.trans (same.trans (law b)))

/-- The ordered typed projection gives exactly EV-3's positions and commitments. -/
theorem wireOfPositions {N k : Nat} (positions : Fin k → Fin N) (core : Fin N → BlsG1) :
    (∀ i ∈ List.ofFn (fun j => (positions j).val), i < (List.ofFn core).length) ∧
      List.ofFn (core ∘ positions) =
        (List.ofFn (fun j => (positions j).val)).map (fun i => (List.ofFn core).getD i 0) := by
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hi
    simpa only [List.length_ofFn] using (positions j).isLt
  · rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    have bound : (positions j).val < (List.ofFn core).length := by simp
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ bound, List.getElem_ofFn]

end ScalarPluginTranscript

end DeviceBinding.AcceptedTranscript
