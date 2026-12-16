-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateReplay

/-! # From two local honest checks to the recorded verifier experiment

This is the schedule with two tagged logical reads, core first, and
possible refusal before the first or after the second. The receipt of
each read comes from the actual cache left by the preceding operation.
An abort after the reads keeps both replies. The verifier receives the
returned cache and computes both addresses from the packet.
-/

namespace DeviceBinding.DateComparison.HonestPair

open Star Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {S P F : Fin 2 → Type} {H Out : Type}
    (V : StarSetting 2 S P F H FieldWord (BbsDate.Decorated Out))

/-- Local correctness compares the verifier's reconstructed address with
the prover's actual query and retains the complete reply word. -/
structure Checked (i : Fin 2) (o : BbsDate.Decorated Out) (x : H) (a : FieldWord) : Prop where
  response : (V.fs i).accepts (V.stmt i o) (V.proof i o) a = true
  address : V.hashOf i o = x
  word : o.2 i = a

variable [DecidableEq H] (σ : Cache H FieldWord)

inductive Steps : Result H Out → Prop
  | stop : Steps (none,σ)
  | both {x y : H} {a b : FieldWord} {ρ τ : Cache H FieldWord}
      {packet : Option (BbsDate.Decorated Out)}
      (separate : x ≠ y)
      (first : (a,ρ) ∈ support ((roStep x).run σ))
      (second : (b,τ) ∈ support ((roStep y).run ρ))
      (gate : ∀ o, packet = some o → V.ok o = true)
      (core : ∀ o, packet = some o → Checked V 0 o x a)
      (plugin : ∀ o, packet = some o → Checked V 1 o y b) :
      Steps (packet,τ)

/-- A pre-read stop leaves the cache unchanged. If both reads occur,
even on a late abort, only their two distinct cells can change. -/
def Footprint (z : Result H Out) : Prop :=
  z = (none,σ) ∨ ∃ x y a b, x ≠ y ∧ z.2 x = some a ∧ z.2 y = some b ∧
    ∀ j, j ≠ x → j ≠ y → z.2 j = σ j

theorem replayed {z : Result H Out} (steps : Steps V σ z) :
    Stable V σ z ∧ Footprint σ z := by
  cases steps with
  | stop => exact ⟨⟨fun _ _ h => h,rfl⟩,.inl rfl⟩
  | @both x y a b ρ τ packet sep first second gate core plugin =>
    obtain ⟨ac,keep₀,other₀⟩ := PSDate.Config.step_data _ _ first
    obtain ⟨bc,keep₁,other₁⟩ := PSDate.Config.step_data _ _ second
    have cell : τ x = some a := keep₁ x a ac
    refine ⟨replay_of_cells V σ _ (fun j t h => keep₁ j t (keep₀ j t h)) ?_,
      .inr ⟨x,y,a,b,sep,cell,bc,fun j hx hy => (other₁ j hy).trans (other₀ j hx)⟩⟩
    intro o released
    obtain ⟨c,xc,wa⟩ := core o released
    obtain ⟨p,yp,wb⟩ := plugin o released
    constructor
    · rw [StarSetting.accepts,Bool.and_eq_true]
      refine ⟨gate o released,List.all_eq_true.mpr (fun i _ => ?_)⟩
      fin_cases i
      · exact wa.symm ▸ c
      · exact wb.symm ▸ p
    · intro i
      fin_cases i
      · change τ (V.hashOf 0 o) = some (o.2 0)
        rw [xc,wa,cell]
      · change τ (V.hashOf 1 o) = some (o.2 1)
        rw [yp,wb]
        exact bc

variable (W : ProbComp (Result H Out)) (localChecks : ∀ z ∈ support W, Steps V σ z)

include localChecks

/-- Full observation, before applying any test. Old table entries survive
and replay adds no fresh cells. Failure of the recorded decision is
exactly the wallet's abort mass. -/
theorem completeness :
    (∀ z ∈ support W, Stable V σ z ∧ Footprint σ z) ∧
    recorded V W = (fun z => (z,z.1.map (fun _ => true),z.2)) <$> W ∧
    Pr{let z ← recorded V W}[z.2.1 ≠ some true] = Pr{let z ← W}[z.1 = none] := by
  have h := fun z hz => replayed V σ (localChecks z hz)
  exact ⟨h,recorded_law V σ W (fun z hz => (h z hz).1),
    failure_eq V σ W (fun z hz => (h z hz).1)⟩

/-- An additional public field test can inspect the whole reported result.
Only its value on returned packets after successful replay is required. -/
theorem publicTest (test : Result H Out × Option Bool × Cache H FieldWord → Prop)
    (fields : ∀ z ∈ support W, ∀ o, z.1 = some o → test (z,some true,z.2)) :
    Pr{let z ← recorded V W}[¬ test z] ≤ Pr{let z ← W}[z.1 = none] := by
  rw [(completeness V σ W localChecks).2.1,prEvent_map]
  refine prEvent_mono_of_support _ _ _ ?_
  intro z hz h
  cases eq : z.1 with
  | none => rfl
  | some o =>
    rw [eq,Option.map_some] at h
    exact False.elim (h (fields z hz o eq))

end DeviceBinding.DateComparison.HonestPair
