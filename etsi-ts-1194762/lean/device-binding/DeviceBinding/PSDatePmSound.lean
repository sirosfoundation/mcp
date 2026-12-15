-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmPorts

/-! # The DATE and polynomial conditions on one signed PS vector

The signed coordinates are derived from the commitment projection in
the order the pseudonym actually uses. The same date coordinate may
also supply one of the polynomial coefficients. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

theorem projected : (C.pm.wire.filterMap fun b => (List.ofFn C.pos)[b]?) =
    List.ofFn (C.pos ∘ C.pm.positions) := by
  have E : C.pm.wire = (List.ofFn C.pm.positions).map Fin.val := by
    rw [List.map_ofFn]
    rfl
  rw [E, List.filterMap_map, ← List.map_ofFn, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro i _
  simp

theorem sound : (C.pair e).Sound := by
  apply C.family.sound e
  · intro o _ p
    fin_cases p
    · exact C.date.wired C.pg (C.dateView o.1) o.1.commitments rfl
    · exact C.pm.wired (C.pmView o.1) o.1.commitments rfl
  · intro M adm o _ p
    fin_cases p
    · change ([C.date.position.val].filterMap fun b =>
        ((List.ofFn C.pos)[b]?).map fun j => C.encode (M j)).length = 1
      simp [List.getElem?_ofFn,C.date.position.isLt]
    · change C.pm.meaning.iss (C.pmView o.1) (C.pm.wire.filterMap fun b =>
        ((List.ofFn C.pos)[b]?).map fun j => C.encode (M j))
      rw [← List.map_filterMap,C.projected,List.map_ofFn]
      refine ⟨List.length_ofFn,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact C.seedRule M adm i

theorem shape (o : Decor) (_ : (C.setting e).ok o = true) : (C.pair e).frame.SetLayout o := by
  have E : (C.toConfig.disclosed o.1.toPacket).map Prod.fst = List.ofFn C.rev := by
    rw [PSDate.Config.disclosed,List.map_ofFn]
    rfl
  refine ⟨C.unique,E.symm ▸ C.distinct,?_,?_⟩
  · change ((C.toConfig.disclosed o.1.toPacket).map Prod.fst).Disjoint (List.ofFn C.pos)
    rw [E]
    exact C.disjoint
  · intro p
    fin_cases p
    · change ([C.date.position.val].filterMap fun b => (List.ofFn C.pos)[b]?).Nodup
      simp [List.getElem?_ofFn,C.date.position.isLt]
    · change (C.pm.wire.filterMap fun b => (List.ofFn C.pos)[b]?).Nodup
      rw [C.projected]
      exact List.nodup_ofFn.mpr ((List.nodup_ofFn.mp C.unique).comp
        (List.nodup_ofFn.mp C.uniqueSeeds))

def polynomial (m : Fin L → BLSScalar) : BlsG1 :=
  Pseudonym.polynomialValue C.pm.scopeScalar
    (fun j => m (C.pos (C.pm.positions j))) • C.pm.scopePoint

def nymCondition (s : PolynomialPseudonymPortStatement k) (v : List BLSScalar)
    (w : Pseudonym.Openings BLSScalar k) : Prop :=
  v = List.ofFn (fun j => (w j).1) ∧
  Pseudonym.polynomialValue C.pm.scopeScalar (fun j => (w j).1) • C.pm.scopePoint = s.nym

noncomputable def relation : (C.pair e).frame.PublicRelation where
  verify pk _ := PS.verify e C.base pk
  predicate := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ values w =>
        values.map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
    | succ _ => exact C.nymCondition

theorem implements (key : PS.Secret BLSScalar L) :
    (C.pair e).frame.Implements (C.relation e) key := by
  refine ⟨fun _ _ h => h,?_⟩
  intro p stmt ops w _ h
  fin_cases p
  · have range := C.date.packed_relation C.pg stmt ops w h
    change (ops.map Prod.fst).map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
    rw [List.map_map]
    exact range
  · obtain ⟨op,nym⟩ := (C.pm.polynomial_relation stmt ops w).mp h
    change C.nymCondition stmt (ops.map Prod.fst) w
    refine ⟨?_,nym⟩
    rw [op]
    exact List.map_ofFn (f := (w : Fin k → BLSScalar × BLSScalar)) (g := Prod.fst)

theorem signedPredicates (o : Decor) (w : (C.pair e).frame.CompositeWitness)
    (h : (C.pair e).frame.PublicHolds (C.relation e) o w) :
    PS.verify e C.base o.1.issuer w.core.values w.core.witness ∧
    C.date.lo ≤ (w.core.values (C.pos C.date.position)).val ∧
    (w.core.values (C.pos C.date.position)).val ≤ C.date.hi ∧
    C.polynomial w.core.values = o.1.nym := by
  have E := (h.2.2.2.2.2 0).2.2.2
  change ((([C.date.position.val].filterMap fun b =>
    (List.ofFn C.pos)[b]?).map w.core.values).map ZMod.val =
      [(w.aux 0).1]) ∧ C.date.lo ≤ (w.aux 0).1 ∧ (w.aux 0).1 ≤ C.date.hi at E
  have eq : (w.core.values (C.pos C.date.position)).val = (w.aux 0).1 := by
    simpa [List.getElem?_ofFn,C.date.position.isLt] using E.1
  rw [eq]
  refine ⟨h.2.2.1,E.2.1,E.2.2,?_⟩
  have P := (h.2.2.2.2.2 1).2.2.2
  change C.nymCondition (C.pmView o.1)
    ((C.pm.wire.filterMap fun b => (List.ofFn C.pos)[b]?).map w.core.values) (w.aux 1) at P
  rw [C.projected, List.map_ofFn] at P
  have vals : (fun j => w.core.values (C.pos (C.pm.positions j))) =
      fun j => (w.aux 1 j).1 := List.ofFn_injective P.1
  unfold polynomial
  rw [vals]
  exact P.2

variable {Nonce : Type} (encode : Nonce → Octets)

def nonceTag : (i : Fin 3) → C.family.Statements i → PluginNonce := by
  intro i
  cases i using Fin.cases with
  | zero => exact fun s => s.context.2.2
  | succ j =>
    cases j using Fin.cases with
    | zero => exact fun s => s.nonce
    | succ _ => exact fun s => s.nonce

def binds (i : Fin 3) (s : C.family.Statements i) (n : Nonce) : Prop :=
  (C.nonceTag i s).val = encode n

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem oneNonce [Fintype Nonce] (inj : Function.Injective encode) :
    NonceBound (C.binds encode) (fun _ => 1) := by
  classical
  intro i s
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact inj (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)

theorem nonce (o : Decor) (n : Nonce) :
    (∀ i, C.binds encode i ((C.setting e).stmt i o) n) ↔ o.1.nonce.val = encode n :=
  ⟨fun h => h 0,fun h i => by fin_cases i <;> exact h⟩

end Config

end DeviceBinding.PSDatePm
