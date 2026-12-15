-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateTable

/-! # Prior hits in the two tagged PS plus DATE slots

Either form of address fixes the public request and the very same
committed DATE point. Once the credential is fixed, this identifies
one fresh blinding. Each covered earlier address costs at most 1/r
in total, regardless of which slot it targets. No fresh nonce, issuer
secret, signing assumption or first-message entropy is used here. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)

local notation "Cache₂" => Table GT L N D
local notation "Transcript" => View GT L N D Msg
local notation "Addr" => Address GT L N D

/-- Public request scope of a possible query, even for an arbitrary
prior cell. An unrelated or malformed string need not be in scope. -/
def InScope (n : PluginNonce) (d : BindingDigest) : Addr → Prop
  | .inl x => x.1.context = (C.context,d,n)
  | .inr text => ∃ a f, C.date.payload ⟨a,d,n⟩ f = text

theorem scope_unique {n n' : PluginNonce} {d d' : BindingDigest} {x : Addr}
    (h : C.InScope n d x) (h' : C.InScope n' d' x) : n = n' ∧ d = d' := by
  cases x with
  | inl p =>
    obtain ⟨_,u⟩ := Prod.mk.inj (h.symm.trans h')
    exact (Prod.mk.inj u).symm
  | inr text =>
    obtain ⟨a,f,ha⟩ := h
    obtain ⟨b,g,hb⟩ := h'
    have st := (C.date.payload_inj (ha.trans hb.symm)).1
    exact ⟨congrArg DateRangePortStatement.nonce st,congrArg DateRangePortStatement.digest st⟩

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)

local notation "Q" => C.queries w nonce digest

theorem query_inScope (t : C.Tape) (i : Fin 2) :
    C.InScope nonce digest (Q t e cyclic i) := by
  fin_cases i
  · rfl
  · exact ⟨_,_,rfl⟩

/-- Both tags disclose the point at the DATE coordinate. -/
theorem query_opening {t u : C.Tape} {i j : Fin 2}
    (eq : Q t e cyclic i = Q u e cyclic j) :
    t.opening C.date.position = u.opening C.date.position := by
  have point : (C.coreStatement w nonce digest t).commitments C.date.position =
      (C.coreStatement w nonce digest u).commitments C.date.position := by
    fin_cases i <;> fin_cases j
    · exact congrArg (fun z : Core L N D => z.commitments C.date.position)
        (Prod.mk.inj (Sum.inl.inj eq)).1
    · exact (Sum.inl_ne_inr eq).elim
    · exact (Sum.inr_ne_inl eq).elim
    · exact congrArg DateRangePortStatement.commitment (C.date.payload_inj (Sum.inr.inj eq)).1
  exact cyclic.injective (add_left_cancel point)

theorem one_blinding (u : BLSScalar) :
    Pr{let t ← C.tapes}[t.opening C.date.position = u] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let row : (Fin N → BLSScalar) →ₗ[BLSScalar] BLSScalar := LinearMap.proj C.date.position
  have hn : row (fun _ => 1) ≠ 0 := one_ne_zero
  have law : (fun t => row t.opening) <$> C.tapes =ᵈ row <$> ($ᵗ (Fin N → BLSScalar)) := by
    simp only [tapes,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun op => ?_
    iterate 3 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _
  have he := law.prEvent_eq (· = u)
  simp only [prEvent_map] at he
  refine he.trans_le ?_
  simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le row (fun _ => 1) hn u

theorem one_cell (x : Addr) :
    Pr{let t ← C.tapes}[∃ i, Q t e cyclic i = x] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t i, Q t e cyclic i = x
  · obtain ⟨u,j,hj⟩ := h
    refine (prEvent_mono _ _ (fun t => t.opening C.date.position = u.opening C.date.position) ?_).trans
      (C.one_blinding _)
    rintro t ⟨i,hi⟩
    exact C.query_opening e cyclic w nonce digest (hi.trans hj.symm)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => h ⟨t,ht⟩)).trans_le zero_le

def Covers (start : Cache₂) (n : PluginNonce) (d : BindingDigest) (prior : Finset Addr) :=
  ∀ x, C.InScope n d x → (start x).isSome → x ∈ prior

def Touched (start : Cache₂) (q : Fin 2 → Addr) := ∃ i, (start (q i)).isSome

theorem touched_le (start : Cache₂) {prior : Finset Addr}
    (h : C.Covers start nonce digest prior) :
    Pr{let t ← C.tapes}[Touched start (Q t e cyclic)] ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun t => ∃ x ∈ prior, ∃ i, Q t e cyclic i = x) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun x _ => C.one_cell e cyclic w nonce digest x))
  rintro t ⟨i,hi⟩
  exact ⟨_,h _ (C.query_inScope e cyclic w nonce digest t i) hi,i,rfl⟩

end DeviceBinding.PSDate.Config
