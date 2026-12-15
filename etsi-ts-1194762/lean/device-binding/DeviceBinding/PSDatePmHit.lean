-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmTable

/-! # Prior exposure for three tagged slots

The core and range payloads bind the date commitment. The PM payload
binds its first coefficient commitment and may or may not use DATE.
A single old address fixes one randomizer. Overlap and any number of
coefficients do not multiply the loss per old address. -/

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

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest
local notation "A" => C.answer w nonce digest

def InScope (n : PluginNonce) (d : BindingDigest) : Addr → Prop
  | .inl x => x.1.context = (C.context,d,n)
  | .inr (i,text) =>
    if i = 0 then ∃ a f, C.date.payload ⟨a,d,n⟩ f = text
    else ∃ cs z f, C.pm.payload ⟨cs,z,d,n⟩ f = text

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem scope_unique {n n' : PluginNonce} {d d' : BindingDigest} {x : Addr}
    (h : C.InScope n d x) (h' : C.InScope n' d' x) : n = n' ∧ d = d' := by
  cases x with
  | inl p =>
    obtain ⟨_,u⟩ := Prod.mk.inj (h.symm.trans h')
    exact (Prod.mk.inj u).symm
  | inr p =>
    obtain ⟨i,text⟩ := p
    simp only [InScope] at h h'
    split at h
    next hi =>
      rw [ite_eq_left hi] at h'
      obtain ⟨a,f,ha⟩ := h
      obtain ⟨b,g,hb⟩ := h'
      have st := (C.date.payload_inj (ha.trans hb.symm)).1
      exact ⟨congrArg DateRangePortStatement.nonce st,congrArg DateRangePortStatement.digest st⟩
    next hi =>
      rw [ite_eq_right hi] at h'
      obtain ⟨a,z,f,ha⟩ := h
      obtain ⟨b,u,g,hb⟩ := h'
      have st := (C.pm.payload_inj (ha.trans hb.symm)).1
      exact ⟨congrArg PolynomialPseudonymPortStatement.nonce st,
        congrArg PolynomialPseudonymPortStatement.digest st⟩

theorem query_inScope (t : C.Tape) (i : Fin 3) :
    C.InScope nonce digest (Q t cyclic i) := by
  fin_cases i
  · rfl
  · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,_,rfl⟩

def coordinate (j : Fin k) (i : Fin 3) :=
  if i = 2 then C.pm.positions j else C.date.position

theorem query_opening (j : Fin k) {t u : C.Tape} {i i' : Fin 3}
    (eq : Q t cyclic i = Q u cyclic i') :
    t.two.opening (C.coordinate j i') = u.two.opening (C.coordinate j i') := by
  have tag (a : C.Tape) (d : Fin 3) : Family.tag (Q a cyclic d) = d := by
    fin_cases d <;> rfl
  have same := (tag t i).symm.trans ((congrArg Family.tag eq).trans (tag u i'))
  subst i
  have point : (C.toConfig.coreStatement w nonce digest t.two).commitments (C.coordinate j i') =
      (C.toConfig.coreStatement w nonce digest u.two).commitments (C.coordinate j i') := by
    fin_cases i'
    · exact congrArg (fun z : PSDate.Core L N D => z.commitments C.date.position)
        (Prod.mk.inj (Sum.inl.inj eq)).1
    · exact congrArg DateRangePortStatement.commitment
        (C.date.payload_inj (Prod.mk.inj (Sum.inr.inj eq)).2).1
    · exact congrArg (fun z : PolynomialPseudonymPortStatement k => z.commitments j)
        (C.pm.payload_inj (Prod.mk.inj (Sum.inr.inj eq)).2).1
  exact cyclic.injective (add_left_cancel point)

theorem one_blinding (j : Fin N) (u : BLSScalar) :
    Pr{let t ← C.tapes}[t.two.opening j = u] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let row : (Fin N → BLSScalar) →ₗ[BLSScalar] BLSScalar := LinearMap.proj j
  have hn : row (fun _ => 1) ≠ 0 := one_ne_zero
  have law : (fun t => row t.two.opening) <$> C.tapes =ᵈ row <$> ($ᵗ (Fin N → BLSScalar)) := by
    simp only [tapes,PSDate.Config.tapes,bind_assoc,pure_bind,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun op => ?_
    iterate 4 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _
  have he := law.prEvent_eq (· = u)
  simp only [prEvent_map] at he
  refine he.trans_le ?_
  simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le row (fun _ => 1) hn u

theorem one_cell (count : 1 ≤ k) (x : Addr) :
    Pr{let t ← C.tapes}[∃ i, Q t cyclic i = x] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t i, Q t cyclic i = x
  · obtain ⟨u,i',hi'⟩ := h
    let j : Fin k := ⟨0,count⟩
    let a := C.coordinate j i'
    refine (prEvent_mono _ _ (fun t => t.two.opening a = u.two.opening a) ?_).trans
      (C.one_blinding _ _)
    rintro t ⟨i,hi⟩
    exact C.query_opening e w nonce digest cyclic j (hi.trans hi'.symm)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => h ⟨t,ht⟩)).trans_le zero_le

def Covers (start : Cache₃) (n : PluginNonce) (d : BindingDigest) (prior : Finset Addr) :=
  ∀ x, C.InScope n d x → (start x).isSome → x ∈ prior

def Touched (start : Cache₃) (q : Fin 3 → Addr) := ∃ i, (start (q i)).isSome

theorem touched_le (start : Cache₃) (count : 1 ≤ k) {prior : Finset Addr}
    (h : C.Covers start nonce digest prior) :
    Pr{let t ← C.tapes}[C.keep t.mask = true ∧ Touched start (Q t cyclic)] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun t => ∃ x ∈ prior, ∃ i, Q t cyclic i = x) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun x _ => C.one_cell e w nonce digest cyclic count x))
  rintro t ⟨_,i,hi⟩
  exact ⟨_,h _ (C.query_inScope e w nonce digest cyclic t i) hi,i,rfl⟩

end Config

end DeviceBinding.PSDatePm
