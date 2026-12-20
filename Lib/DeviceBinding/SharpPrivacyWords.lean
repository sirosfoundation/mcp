-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixedReads

/-! Disintegrate the checked joint DATE law by its explicit uniform
word. The resulting simulator takes a supplied raw word, including one
equal to a previously recorded value. Combine it with the fixed-word
holder and validity laws. No conditioning on effective scalars. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

section Labelled

variable {A : Type}

def labelled (f : FieldWord → ProbComp A) : ProbComp (A × FieldWord) := do
  let i ← $ᵗ FieldWord
  (fun a => (a,i)) <$> f i

theorem at_label (f : FieldWord → ProbComp A) (c : FieldWord) (a : A) :
    Pr{let z ← labelled f}[z = (a,c)] =
      (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * Pr{let x ← f c}[x = a] := by
  rw [labelled,prEvent_bind_eq_sum_fintype,Finset.sum_eq_single c]
  · rw [SampleableType.prEvent_uniformSample_eq_singleton,prEvent_map]
    simp only [Prod.mk.injEq,and_true]
  · intro j _ ne
    rw [prEvent_map]
    exact mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_not _ _ fun _ e =>
      ne (congrArg Prod.snd e))
  · exact fun away => (away (Finset.mem_univ _)).elim

theorem per_label (f g : FieldWord → ProbComp A) (h : labelled f =ᵈ labelled g)
    (c : FieldWord) : f c =ᵈ g c := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro a
  have E := h.prEvent_eq (· = (a,c))
  rw [at_label,at_label] at E
  have nz : (Fintype.card FieldWord : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have T := congrArg (fun z : ℝ≥0∞ => (Fintype.card FieldWord : ℝ≥0∞) * z) E
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _),
    one_mul] using T

end Labelled

variable (d : Request) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (cycle : Function.Bijective (fun z : BLSScalar => z • pg.Y1))
    (op : BLSScalar × BLSScalar)

def dateReal (c : FieldWord) : ProbComp DateProof := do
  let t ← $ᵗ Tape d
  pure (produce d pg s cycle op t c)

def datePublic (c : FieldWord) : ProbComp DateProof := do
  let t ← $ᵗ Tape d
  pure (PSDate.Privacy.fakeDate d pg s cycle (scalarAnswer c) t)

theorem date_fixed (rel : DateRange.Related (dateModel d pg s cycle) (dateWitness d op))
    (c : FieldWord) : dateReal d pg s cycle op c =ᵈ datePublic d pg s cycle c := by
  refine per_label (dateReal d pg s cycle op) (datePublic d pg s cycle) ?_ c
  have E := TaggedDate.simulation d pg s cycle op Address.date rel
  have swap := EvalDistEq.bind_bind_swap ($ᵗ Tape d) ($ᵗ FieldWord)
    (fun t reply => pure (produce d pg s cycle op t reply,reply))
  simp only [labelled,dateReal,datePublic,map_bind,map_pure]
  exact swap.symm.trans E

variable (p : Parameters) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (rho : BLSScalar) (t : Coins)

def localSim (v : Points) (a b c : FieldWord) : ProbComp Extended := do
  let mask ← $ᵗ Mask
  let h ← $ᵗ BLSScalar
  let date ← datePublic d p.pg (front p d n hash v).dateView cyclic c
  pure (assemble v (corePublic a b mask h) (date,c))

def atWords (a b c : FieldWord) : ProbComp Extended := do
  let mask ← $ᵗ Mask
  let h ← $ᵗ BLSScalar
  let board ← $ᵗ Tape d
  pure (answer p d n hash cyclic w rho t mask h board a b c)

/-- Conditional on any supplied raw words, all three returned proofs
can be simulated on the same public preparation and digest. -/
theorem local_law (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi)
    (a b c : FieldWord) :
    atWords d p n hash cyclic w rho t a b c =ᵈ
      localSim d p n hash cyclic (walletPoints p n w t rho) a b c := by
  let v := walletPoints p n w t rho
  let date := (front p d n hash v).dateView
  have rel := dateWitness_related d p.pg date cyclic (w.value,rho) rfl lo hi
  have H := shifted (w.holder + t.shift) (secrets w t rho) a b
  let f := fun y : CoreView => fun proof : DateProof => assemble v y (proof,c)
  have E := H.bind (f := fun y => f y <$> dateReal d p.pg date cyclic (w.value,rho) c)
    (g := fun y => f y <$> datePublic d p.pg date cyclic c)
    (fun y => (date_fixed d p.pg date cyclic (w.value,rho) rel c).map (f y))
  simp only [dateReal,datePublic,map_bind,map_pure,bind_assoc,pure_bind] at E
  simp only [atWords,localSim,datePublic,bind_assoc,pure_bind]
  exact E

end Supplied

end DeviceBinding.SharpDate.Privacy
