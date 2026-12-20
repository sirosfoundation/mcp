-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalDeviceSlot
import DeviceBinding.NativeJoint

/-! # The mixed verifier with a canonical device key

The three scalar ports use the registered BBS, date and pseudonym challenge
interfaces. Their input payloads are parameterized by the respective native
compact verifier, with injectivity on its own canonical statement/first-message
domain. Correspondence with CD-7, RP-7 and PM-7 and the scalar extraction
hypotheses are separate representation obligations. The device port uses the
canonical key decoder and the existing non-batched verifier.
-/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- The native compact reader of one scalar proof, including its H2S preimage payload. -/
structure ScalarVerifierPort (Out : Type) where
  Stmt : Type
  Proof : Type
  Commit : Type
  fs : CompactFS Stmt Proof Commit Nat
  statement : Out → Stmt
  proof : Out → Proof
  payload : Stmt → Commit → ByteArray
  payload_inj : ∀ s c s' c', payload s c = payload s' c' → s = s' ∧ c = c'

/-- The raw presentation reader at the canonical device slot. -/
structure CanonicalDevicePort {G1 Tom : Type} {limbs reps coreCount : Nat}
    (codec : DeviceCanonicalCodecs G1 Tom limbs reps coreCount) (Out : Type) where
  statement : Out → codec.Stmt
  first : Out → codec.First
  response : Out → DeviceResponses limbs reps

/-- Use the actual raw verifier message and binding tail as the canonical input. A native
    source reader has to prove that these fields decode for each admitted presentation. -/
def CanonicalDevicePort.ofBytes {G1 Tom Out : Type} {limbs reps coreCount : Nat}
    (codec : DeviceCanonicalCodecs G1 Tom limbs reps coreCount)
    (msg : Out → ByteArray) (tail : Out → DeviceBindingTailBytes)
    (response : Out → DeviceResponses limbs reps)
    (messageDecodes : ∀ o, ∃ d, codec.decodeMessage (msg o) = some d)
    (tailDecodes : ∀ o, ∃ a, codec.readTail (tail o) = some a) : CanonicalDevicePort codec Out where
  statement o := ⟨msg o, messageDecodes o⟩
  first o := ⟨tail o, tailDecodes o⟩
  response := response


namespace CanonicalFourSlot

abbrev Key := (ByteArray × ByteArray) ⊕ LogicalDeviceKey

/-- The scalar key uses the actual registered DST for this slot. -/
def scalarKey (i : Fin 3) (payload : ByteArray) : Key :=
  match mixedAddress i.castSucc payload with
  | .hashToScalar dst text => .inl (dst, text)
  | .sha256 _ => .inl (ByteArray.empty, payload)

theorem scalarKey_role (i : Fin 3) (payload : ByteArray) :
    mixedAddressRole (scalarKey i payload) = mixedAddress i.castSucc payload := by
  fin_cases i <;> rfl

theorem scalarKey_inj (i : Fin 3) : Function.Injective (scalarKey i) := by
  intro a b h
  fin_cases i <;> exact congrArg Prod.snd (Sum.inl.inj h)

variable {G1 Tom Out : Type} {limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "DeviceView" => DeviceAnswer profile limbs cfg.reps cfg.bc

abbrev Stmt : Fin 4 → Type := Fin.lastCases codec.Stmt (fun i => (scalar i).Stmt)
abbrev Commit : Fin 4 → Type := Fin.lastCases codec.First (fun i => (scalar i).Commit)
abbrev Proof : Fin 4 → Type := Fin.lastCases (codec.CompactProof (profile := profile))
  (fun i => ((scalar i).Proof × FieldWord) × DeviceView)

variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)

/-- The setting uses the existing native verifiers and their correct padding adapters. -/
noncomputable def setting : StarSetting 4 (Stmt codec scalar) (Proof (profile := profile) codec scalar)
    (Commit codec scalar) Key Answer (Out × (Fin 4 → Answer)) where
  fs := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Stmt, Proof, Commit, Fin.lastCases_last] using
        (codec.compactFS (profile := profile) order messageHash pg GT HT)
    · simpa only [Stmt, Proof, Commit, Fin.lastCases_castSucc] using
        (compactFSWithPadding (Equiv.refl Answer) (compactScalarWordFS (scalar i).fs))
  stmt := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Stmt, Fin.lastCases_last] using (device.statement ∘ Prod.fst)
    · simpa only [Stmt, Fin.lastCases_castSucc] using ((scalar i).statement ∘ Prod.fst)
  proof := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Proof, Fin.lastCases_last] using
        (fun z : Out × (Fin 4 → Answer) =>
          (⟨device.first z.1, device.response z.1, z.2 (Fin.last 3)⟩ : codec.CompactProof (profile := profile)))
    · simpa only [Proof, Fin.lastCases_castSucc] using
        (fun z : Out × (Fin 4 → Answer) => (((scalar i).proof z.1, (z.2 i.castSucc).1), (z.2 i.castSucc).2))
  hashIn := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Stmt, Commit, Fin.lastCases_last] using codec.mixedHashIn
    · simpa only [Stmt, Commit, Fin.lastCases_castSucc] using
        (fun s c => scalarKey i ((scalar i).payload s c))
  hashIn_inj i := by
    fin_cases i
    · exact fun s c s' c' h => (scalar 0).payload_inj s c s' c' (scalarKey_inj 0 h)
    · exact fun s c s' c' h => (scalar 1).payload_inj s c s' c' (scalarKey_inj 1 h)
    · exact fun s c s' c' h => (scalar 2).payload_inj s c s' c' (scalarKey_inj 2 h)
    · exact fun _ _ _ _ h => codec.mixedHashIn_inj h
  ok := ok ∘ Prod.fst

/-- The separately parsed native addresses, before oracle decoration. -/
def keys : Fin 4 → Out → Key :=
  Fin.lastCases (fun o => codec.mixedHashIn (device.statement o) (device.first o))
    (fun i o =>
      let s := (scalar i).statement o
      scalarKey i ((scalar i).payload s ((scalar i).fs.firstMsg s ((scalar i).proof o))))

/-- Only the scalar payload is needed to classify the slot. The logical device key has its own
    sum tag and is encoded by the ACL2 binding-input function in the concrete experiment. -/
def rolePayload : Fin 4 → Out → ByteArray :=
  Fin.lastCases (fun _ => ByteArray.empty) (fun i o =>
    let s := (scalar i).statement o
    (scalar i).payload s ((scalar i).fs.firstMsg s ((scalar i).proof o)))

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
theorem keys_role (i : Fin 4) (o : Out) :
    mixedAddressRole (keys codec scalar device i o) = mixedAddress i (rolePayload scalar i o) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [keys, rolePayload, Fin.lastCases_last]
    rfl
  · simp only [keys, rolePayload, Fin.lastCases_castSucc]
    exact scalarKey_role _ _

theorem setting_hashOf (i : Fin 4) (z : Out × (Fin 4 → Answer)) :
    (setting (profile := profile) codec scalar device order messageHash pg GT HT ok).hashOf i z =
      keys codec scalar device i z.1 := by
  fin_cases i <;> rfl

/-- The predicate computed by the native readers from a scalar residue or a device tuple. -/
noncomputable def nativeCheckAt : Fin 4 → Out → (Nat ⊕ DeviceView) → Bool := by
  classical
  exact Fin.lastCases (fun o reply => match reply with
    | .inl _ => false
    | .inr a => decide (nativeDeviceChecks order messageHash pg GT HT
        (codec.nativeStatement (device.statement o) cfg.bx)
        (⟨codec.nativeFirst (device.statement o) (device.first o), device.response o⟩, a)))
    (fun i o reply => match reply with
      | .inl c => (scalar i).fs.accepts ((scalar i).statement o) ((scalar i).proof o) c
      | .inr _ => false)

theorem setting_accepts_at [DecidableEq Answer] (i : Fin 4) (o : Out) (a : Fin 4 → Answer) :
    let S := setting (profile := profile) codec scalar device order messageHash pg GT HT ok
    (S.fs i).accepts (S.stmt i (o, a)) (S.proof i (o, a)) (a i) =
      nativeCheckAt (profile := profile) codec scalar device order messageHash pg GT HT i o
        (mixedReply (keys codec scalar device i o) (a i)) := by
  classical
  fin_cases i
  · exact mixedScalar_accepts (scalar 0).fs _ _ (a 0)
  · exact mixedScalar_accepts (scalar 1).fs _ _ (a 1)
  · exact mixedScalar_accepts (scalar 2).fs _ _ (a 2)
  · change (decide (nativeDeviceChecks order messageHash pg GT HT _ _) && decide (a 3 = a 3)) = _
    simp only [decide_true, Bool.and_true]
    rfl

/-- Boolean acceptance correspondence for the actual four-port setting. -/
theorem setting_accepts [DecidableEq Answer] (o : Out) (a : Fin 4 → Answer) :
    (setting (profile := profile) codec scalar device order messageHash pg GT HT ok).accepts (o, a) a =
      (ok o && (List.finRange 4).all fun i =>
        nativeCheckAt (profile := profile) codec scalar device order messageHash pg GT HT i o
          (mixedReply (keys codec scalar device i o) (a i))) := by
  simp only [StarSetting.accepts]
  congr 1
  apply congrArg (List.all (List.finRange 4))
  funext i
  exact setting_accepts_at codec scalar device order messageHash pg GT HT ok i o a

/-- The guarded native game checks the output and every native reply in wire slot order. -/
noncomputable def nativeAccepts (admissible : Out → Prop) (o : Out)
    (replies : Fin 4 → Nat ⊕ DeviceView) : Bool := by
  classical
  exact (ok o && decide (admissible o)) &&
    (List.finRange 4).all fun i =>
      nativeCheckAt (profile := profile) codec scalar device order messageHash pg GT HT i o (replies i)

theorem setting_restricted_accepts [DecidableEq Answer] (admissible : Out → Prop)
    (o : Out) (a : Fin 4 → Answer) :
    (restrictS (setting (profile := profile) codec scalar device order messageHash pg GT HT ok)
      (fun z => admissible z.1)).accepts (o, a) a =
        nativeAccepts (profile := profile) codec scalar device order messageHash pg GT HT ok admissible o
          (fun i => mixedReply (keys codec scalar device i o) (a i)) := by
  simp only [StarSetting.accepts, restrictS, nativeAccepts]
  congr 1
  apply congrArg (List.all (List.finRange 4))
  funext i
  exact setting_accepts_at codec scalar device order messageHash pg GT HT ok i o a

end CanonicalFourSlot

end DeviceBinding
