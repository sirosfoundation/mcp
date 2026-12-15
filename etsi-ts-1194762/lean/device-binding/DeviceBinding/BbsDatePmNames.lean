-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmContinuation

/-! # Which initial cells can affect the triple

Each physical position in the logical tagged table fixes one point.
The argument uses no independence assumption across the two plugins. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)
open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N
local notation "Result₃" => View L N k Msg
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check


def PMNames (a : ByteArray) (v : Points N) : Prop :=
  ∃ z f, a = C.pm.payload ⟨v ∘ C.pm.positions,z,p.digest,p.ds.nonce⟩ f

def Names (a : Addresses) (v : Points N) : Prop :=
  match a with
  | .inl t => p.Names (0,t) (v C.date.position)
  | .inr (j,t) => if j = 0 then p.Names (1,t) (v C.date.position)
    else C.PMNames p t v

def Clear (τ : State) (v : Points N) : Prop :=
  ∀ a, C.Names p a v → cache τ a = none

def InScope (a : Addresses) : Prop := ∃ v, C.Names p a v

def Covers (τ : State) (s : Finset Addresses) : Prop :=
  ∀ a, C.InScope p a → (cache τ a).isSome → a ∈ s

theorem pairClear {τ : State} {v : Points N} (hc : C.Clear p τ v) :
    p.Clear τ.1 (v C.date.position) := by
  rintro ⟨i,t⟩ hi
  fin_cases i
  · exact hc (.inl t) hi
  · exact hc (.inr (0,t)) hi

theorem pmClear {τ : State} {v : Points N} (hc : C.Clear p τ v)
    (a : ByteArray) (ha : C.PMNames p a v) : τ.2 a = none :=
  hc (.inr (1,a)) ha

def coordinate (j : Fin k) : Addresses → Fin N
  | .inl _ => C.date.position
  | .inr (i,_) => if i = 0 then C.date.position else C.pm.positions j

theorem identifies {q : C.toConfig.Single U} {a : Addresses} {y v : Points N}
    (j : Fin k) (f : C.Names p a y) (g : C.Names q a v) :
    p.nonce = q.nonce ∧ y (C.coordinate j a) = v (C.coordinate j a) := by
  rcases a with t|⟨i,t⟩
  · have eq := p.identifies (q := q) (k := (0,t)) f g
    exact ⟨eq.1,eq.2.1⟩
  · fin_cases i
    · have eq := p.identifies (q := q) (k := (1,t)) f g
      exact ⟨eq.1,eq.2.1⟩
    · change C.PMNames p t y at f
      change C.PMNames q t v at g
      obtain ⟨u,F,rfl⟩ := f
      obtain ⟨_,_,eq⟩ := g
      have st := (C.pm.payload_inj eq).1
      have n : octets p.nonce.val = octets q.nonce.val :=
        congrArg (fun u : PolynomialPseudonymPortStatement k => u.nonce.val) st
      exact ⟨Subtype.ext (by simpa only [bytes_octets] using congrArg bytes n),
        congrArg (fun u : PolynomialPseudonymPortStatement k => u.commitments j) st⟩

theorem names_le (j : Fin k) (a : Addresses) :
    Pr{let r ← $ᵗ Coins₂}[C.Names p a (p.actual w r)] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : C.InScope p a
  · obtain ⟨v,hv⟩ := h
    exact (prEvent_mono _ _ (fun r => p.actual w r (C.coordinate j a) = v (C.coordinate j a))
      (fun r hr => (C.identifies p j hr hv).2)).trans (p.point_le w _ _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun _ hr => h ⟨_,hr⟩)).trans_le zero_le

theorem prior_le (h : 1 ≤ k) (τ : State) {s : Finset Addresses} (cover : C.Covers p τ s) :
    Pr{let r ← $ᵗ Coins₂}[¬ C.Clear p τ (p.actual w r)] ≤
      (s.card : ℝ≥0∞) / blsOrder := by
  classical
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun r => ∃ a ∈ s, C.Names p a (p.actual w r)) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun a _ => C.names_le p w ⟨0,h⟩ a))
  intro r hit
  by_contra miss
  apply hit
  intro a ha
  by_contra hne
  exact miss ⟨a,cover _ ⟨_,ha⟩ (Option.isSome_iff_ne_none.mpr hne),ha⟩

end DeviceBinding.BbsDatePm.Config
