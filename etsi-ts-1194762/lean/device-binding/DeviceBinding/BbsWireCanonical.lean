-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBbsVerification

namespace DeviceBinding.AcceptedTranscript

-- Local descriptions of the two private scalar-word operations in the source
-- reader. Definitional equality is checked where the actual reader is used.
private def decodeResponseWord (word : Octets) : Option BLSScalar :=
  let value := unsigned word
  if value = 0 ∨ value ≥ blsOrder then none else some (value : BLSScalar)

private def encodeResponseWords {n : Nat} (values : Fin n → BLSScalar) : Octets :=
  (List.ofFn values).flatMap (fun x => frameUint 32 x.val)


private theorem decodedList_frame {A : Type} (decode : Octets → Option A)
    (encode : A → Octets) (valid : A → Prop) (width : Nat)
    (wordOK : ∀ w a, w.length = width → decode w = some a → encode a = w ∧ valid a)
    {words : List Octets} {values : List A} (lengths : ∀ w ∈ words, w.length = width)
    (read : words.mapM decode = some values) :
    values.flatMap encode = words.flatten ∧ ∀ a ∈ values, valid a := by
  induction words generalizing values with
  | nil =>
    cases Option.some.inj read
    simp
  | cons w ws ih =>
    rw [List.mapM_cons] at read
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail, ht, out⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj out
    obtain ⟨thisFrame, thisOK⟩ := wordOK w a (lengths _ (by simp)) ha
    obtain ⟨tailFrame, tailOK⟩ := ih (fun x mem => lengths _ (List.mem_cons_of_mem _ mem)) ht
    simpa [thisFrame, tailFrame] using And.intro thisOK tailOK

private theorem decodedVector_frame {A : Type} {decode : Octets → Option A}
    (encode : A → Octets) (valid : A → Prop) {width count : Nat}
    (wordOK : ∀ w a, w.length = width → decode w = some a → encode a = w ∧ valid a)
    {input : Octets} {values : Fin count → A} (read : readVector decode width count input = some values) :
    (List.ofFn values).flatMap encode = input ∧ ∀ i, valid (values i) := by
  obtain ⟨words,_,joined,lengths,readWords⟩ := readVector_provenance read
  obtain ⟨framed,checked⟩ := decodedList_frame decode encode valid width wordOK lengths readWords
  exact ⟨framed.trans joined, fun i => checked _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

private theorem decodedPoints_frame {n : Nat} {raw : Octets} {values : Fin n → BlsG1}
    (read : readVector (fun word => readBlsG1 false (bytes word)) 48 n raw = some values) :
    frameBbsPointWords values = raw ∧ ∀ i, (values i).val ≠ 0 := by
  refine decodedVector_frame serializeG1 (fun a => a.val ≠ 0) ?_ read
  intro w a _ ha
  have facts := readBlsG1_checked ha
  refine ⟨?_,facts.2.1 rfl⟩
  rw [serializeG1,facts.1]
  simp [octets,bytes]

private theorem decodedScalars_frame {n : Nat} {raw : Octets} {values : Fin n → BLSScalar}
    (read : readVector decodeResponseWord 32 n raw = some values) :
    encodeResponseWords values = raw ∧ ∀ i, values i ≠ 0 := by
  refine decodedVector_frame (fun (a : BLSScalar) => frameUint 32 a.val) (· ≠ 0) ?_ read
  intro w a length ha
  unfold decodeResponseWord at ha
  dsimp only at ha
  split at ha
  · cases ha
  next admissible =>
    cases Option.some.inj ha
    have small : unsigned w < blsOrder := by omega
    have value : ((unsigned w : Nat) : BLSScalar).val = unsigned w := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt small]
    refine ⟨?_,?_⟩
    · rw [value, ← length, frameUint_unsigned]
    · intro zero
      have := congrArg ZMod.val zero
      rw [value,ZMod.val_zero] at this
      omega

/-- An accepted raw CD-5 proof has no alternative serialization in this reader.
Every point is nonidentity and every response and the challenge are nonzero. -/
theorem readBbsProofWords_canonical {L disclosed committed : Nat} {raw : Octets}
    {words : BbsProofWords (L-disclosed) committed}
    (read : readBbsProofWords L disclosed committed raw = some words) :
    words.Canonical ∧ words.frame = raw := by
  obtain ⟨count,first,responses,opening,hCount,blocks,firstRead,respRead,commitRead,openRead⟩ :=
    readBbsProofWords_exact read
  obtain ⟨firstFrame,firstOK⟩ := decodedPoints_frame firstRead
  obtain ⟨respFrame,respOK⟩ := decodedScalars_frame respRead
  obtain ⟨commitFrame,commitOK⟩ := decodedPoints_frame commitRead
  obtain ⟨openFrame,openOK⟩ := decodedScalars_frame openRead
  refine ⟨⟨firstOK,respOK,commitOK,openOK,commitFrame.symm⟩,?_⟩
  obtain ⟨sizes,bytesEq⟩ := wireBlocks_exact blocks
  have countSize : count.length = 8 := (List.cons.inj sizes).1
  have countFrame : frameUint 8 committed = count := by rw [← hCount, ← countSize, frameUint_unsigned]
  change frameUint 8 committed ++ frameBbsPointWords words.firstPoints ++ encodeResponseWords words.responses ++
    frameBbsPointWords words.commitments ++ encodeResponseWords words.openingsAndChallenge = raw
  simpa only [countFrame,firstFrame,respFrame,commitFrame,openFrame,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using bytesEq

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.readBbsProofWords_canonical
