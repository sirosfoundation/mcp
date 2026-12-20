-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecPositionChecks

namespace DeviceBinding.SharpVec.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest.Online OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
variable {L N D : ℕ} {Msg St Nonce : Type}
variable (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    [DecidableEq (Address L N D)] [SampleableType Nonce] (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => play R V q₂ limit


def Wrong (z : View L N D Msg Nonce) : Prop :=
  let p := R.parameters z.1
  Replay.Accepted p (V.nonce p z.2.2.1) V.hash z.1 z.2.2.2 ∧
  WrongDisplay p z.2.2.2.1 (R.policy p) z.2.1

theorem wrong_bound [Fintype Nonce] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    Pr{let z ← original R V}[Wrong R V z] ≤
      Replay.price Nonce q₁ q₂ limit + charge R V q₂ limit := by
  obtain ⟨_,_,miss,none,_⟩ := recovery R V q₂ limit q₁ s h
  refine le_trans (prEvent_mono _ _ _ ?_) (none.trans miss)
  intro z bad
  exact ⟨bad.1,no_explanation _ _ _ _ _ bad.2⟩

/-- Raw uniqueness is needed only for a stronger conclusion than an
encoded match. Only admissible vectors for this holder are considered. -/
def UniqueAt (p : Config L N D) (w : Honest.Credential L) (a : Honest.Entry L Msg) : Prop :=
  ∀ m : Fin L → Msg, (R.policy p).admits m (subject p w).1 = true →
    (R.policy p).encode ∘ m = w.value → m = a.raw

def Ambiguous (r : Trial L N D Msg Nonce) : Prop :=
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  let y := r.1.2.2.2
  Replay.Accepted p n V.hash r.1.1 y.1 ∧
  ∃ (w : Honest.Credential L) (rho : Fin N → BLSScalar) (a : Honest.Entry L Msg),
    submit p n V.hash y = some (.credential w rho) ∧
    Record p r.1.1 (R.policy p) r.1.2.1 w a ∧ ¬ UniqueAt R p w a

def Identified (r : Trial L N D Msg Nonce) : Prop :=
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  let y := r.1.2.2.2
  Framed p n V.hash r.1.1 (R.policy p) r.1.2.1 y ∧
  ∃ (w : Honest.Credential L) (rho : Fin N → BLSScalar) (a : Honest.Entry L Msg),
    submit p n V.hash y = some (.credential w rho) ∧
    Record p r.1.1 (R.policy p) r.1.2.1 w a ∧ UniqueAt R p w a

def RawMiss (r : Trial L N D Msg Nonce) : Prop :=
  let p := R.parameters r.1.1
  Replay.Accepted p (V.nonce p r.1.2.2.1) V.hash r.1.1 r.1.2.2.2.1 ∧ ¬ Identified R V r

omit [DecidableEq (Address L N D)] [SampleableType Nonce] in
theorem identify (r : Trial L N D Msg Nonce) (bad : RawMiss R V r) :
    Miss R V r ∨ Ambiguous R V r := by
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  by_cases ha : Framed p n V.hash r.1.1 (R.policy p) r.1.2.1 r.1.2.2.2
  · have dh := (framed_iff _ _ _ _ _ _ _ bad.1).mp ha
    obtain ⟨s,w,rho,a,_,_,report,_,row⟩ := dh
    exact .inr ⟨bad.1,w,rho,a,report,row,
      fun uniq => bad.2 ⟨ha,w,rho,a,report,row,uniq⟩⟩
  · exact .inl ⟨bad.1,ha⟩

theorem raw_bound [Fintype Nonce] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    Pr{let z ← T}[RawMiss R V z] ≤
      Replay.price Nonce q₁ q₂ limit + charge R V q₂ limit +
      Pr{let z ← T}[Ambiguous R V z] := by
  have miss := (recovery R V q₂ limit q₁ s h).2.2.1
  exact (prEvent_mono _ _ _ (identify R V)).trans
    ((prEvent_or_le _ _ _).trans (add_le_add miss le_rfl))

theorem raw_injective [Fintype Nonce] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s)
    (inj : ∀ p, R.Installed p → ∀ pk a b,
      (R.policy p).admits a pk = true → (R.policy p).admits b pk = true →
      (R.policy p).encode ∘ a = (R.policy p).encode ∘ b → a = b) :
    Pr{let z ← T}[RawMiss R V z] ≤
      Replay.price Nonce q₁ q₂ limit + charge R V q₂ limit := by
  have miss := (recovery R V q₂ limit q₁ s h).2.2.1
  refine le_trans (prEvent_mono _ _ _ ?_) miss
  intro r bad
  apply (identify R V r bad).resolve_right
  rintro ⟨_,w,rho,a,_,row,ne⟩
  apply ne
  intro m adm eq
  have old := (Honest.row _ _ _ _ _ _ row.exact).1
  rw [row.key] at old
  exact inj _ (R.installed r.1.1) _ _ _ adm old (eq.trans row.encoding.symm)

end DeviceBinding.SharpVec.Keyed.Sample
