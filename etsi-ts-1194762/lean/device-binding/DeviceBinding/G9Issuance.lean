-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourSocket
import DeviceBinding.P256Order
import Socket.Statements.Unforge

namespace DeviceBinding.CanonicalFourSlot
open Star Socket

variable {G1 Tom Out Msg : Type} {limbs coreCount L k : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (hash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates hash pg GT HT ok core plugins

private theorem registeredValues {α : Type} {c n : Nat} (signed : Fin c → Fin L)
    (position : Fin n → Fin c) (value : Fin L → α) :
    (List.ofFn fun i => (position i).val).filterMap (fun b => ((List.ofFn signed)[b]?).map value) =
      List.ofFn (fun j => value (signed (position j))) := by
  have look (i : Fin n) : ((List.ofFn signed)[(position i).val]?).map value =
      some (value (signed (position i))) := by simp
  have ofFnMap {Y : Type} (f : Fin n → Y) : (List.ofFn fun i : Fin n => i).map f = List.ofFn f := by
    rw [List.map_ofFn]
    rfl
  rw [← ofFnMap (fun i => (position i).val), ← ofFnMap (fun i => value (signed (position i))),
    List.filterMap_map, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro i _
  exact look i

/-- An issuance handler checks the seed scalars and the device limbs on the selected
raw attributes. The date entry reads one signed attribute. Ordered lookups transport
these checks to all three plugin issuance predicates on every typed output. -/
theorem g9RegisteredIssLink (enc : Msg → BLSScalar) (admits : (Fin L → Msg) → Prop)
    (signed : Fin coreCount → Fin L) (day : Fin coreCount) (seeds : Fin k → Fin coreCount)
    (coreIndex : ∀ o, core.committedIndexes ((scalar 0).statement o) = List.ofFn signed)
    (dateWire : ∀ o, (plugins 0).wire o = [day.val])
    (seedWire : ∀ o, (plugins 1).wire o = List.ofFn (fun i => (seeds i).val))
    (dateRule : ∀ s xs, xs.length = 1 → (plugins 0).meaning.iss s xs)
    (seedRule : ∀ s xs, xs.length = k → (∀ x ∈ xs, x ≠ 0) → (plugins 1).meaning.iss s xs)
    (seedChecks : ∀ M, admits M → ∀ i, enc (M (signed (seeds i))) ≠ 0)
    (deviceChecks : ∀ M, admits M → IsDeviceEncoding cfg.bx
      (List.ofFn fun j => (enc (M (signed (codec.request.corePosition j)))).val)) :
    IssLink X enc admits := by
  intro M o p hM
  fin_cases p
  · change (plugins 0).meaning.iss _ (((plugins 0).wire o.1).filterMap _)
    apply dateRule
    change ((((plugins 0).wire o.1).filterMap (fun b =>
      ((core.committedIndexes ((scalar 0).statement o.1))[b]?).map fun j => enc (M j))).length = 1)
    simp [dateWire, coreIndex]
  · change (plugins 1).meaning.iss _ (((plugins 1).wire o.1).filterMap (fun b =>
      ((core.committedIndexes ((scalar 0).statement o.1))[b]?).map fun j => enc (M j)))
    rw [seedWire, coreIndex, registeredValues]
    apply seedRule _ _ (by simp)
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact seedChecks M hM i
  · change IsDeviceEncoding cfg.bx (((List.ofFn fun j => (codec.request.corePosition j).val).filterMap
      (fun b => ((core.committedIndexes ((scalar 0).statement o.1))[b]?).map fun i => enc (M i))).map _)
    rw [coreIndex, registeredValues, List.map_ofFn]
    exact deviceChecks M hM

end DeviceBinding.CanonicalFourSlot
