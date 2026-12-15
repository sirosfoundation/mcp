-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MenuReliability

/-! # A test for selection after observing the setup

Publish a uniform index a. At request i, a proof reveals a private bit
only when i = a. Every fixed request has distance exactly 1/n. A verifier
who sees the setup first can recover the bit with a single request.
These are artificial response programs testing a premise of the theorem.
No deployed protocol is modeled here. -/

namespace Socket.Credential.Session.Visible.Selection

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {I : Type} [DecidableEq I]

def reply (bit : Bool) (a i : I) : ProbComp Bool :=
  pure (if i = a then bit else false)

def single (a : I) : List (Round Unit I Bool) :=
  [⟨fun _ _ => pure (a,(),()),fun _ _ _ => ()⟩]

abbrev Record (I : Type) := I × History Unit Unit I Bool

def read (r : Record I) : Bool :=
  match r.2.1 with
  | [] => false
  | (_,out) :: _ => out.1

theorem selected (p : ProbComp I) (bit : Bool) :
    read <$> interact p (reply bit) single (fun _ => ()) =ᵈ (pure bit : ProbComp Bool) := by
  simp only [interact,showWith,single,run,answer,reply,ite_true,pure_bind,map_pure,map_bind,read]
  exact EvalDistEq.bind_const _ _

theorem adaptive_distance (p : ProbComp I) :
    tv (interact p (reply false) single (fun _ => ()))
      (interact p (reply true) single (fun _ => ())) = 1 := by
  let : MeasurableSpace (Record I) := ⊤
  let : MeasurableSpace Bool := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have H := measureETVDist_map_le
    (interact p (reply false) single (fun _ => ()))
    (interact p (reply true) single (fun _ => ())) read Measurable.of_discrete
  have E : measureETVDist (read <$> interact p (reply false) single (fun _ => ()))
      (read <$> interact p (reply true) single (fun _ => ())) = 1 := by
    unfold measureETVDist
    rw [(selected p false).evalDist_eq,(selected p true).evalDist_eq]
    exact measureETVDist_pure_pure_of_ne (by decide)
  exact E.ge.trans H

theorem fixed_mass (p : ProbComp I) (i : I) :
    tv (showWith p (fun a => reply false a i))
      (showWith p (fun a => reply true a i)) = Pr{let x ← p}[x = i] := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSpace Bool := ⊤
  rw [showWith_distance,average]
  have E := prEvent_bind_eq_lintegral_of_discrete p pure (fun x => x = i)
  rw [bind_pure] at E
  refine (lintegral_congr ?_).trans E.symm
  intro a
  by_cases e : i = a
  · subst a
    simp only [reply,ite_true]
    have K : tv (pure false) (pure true) = 1 :=
      measureETVDist_pure_pure_of_ne (by decide)
    simp [K]
  · simp [reply,e,Ne.symm e,same]

theorem fixed_uniform [Fintype I] [SampleableType I] (i : I) :
    tv (showWith ($ᵗ I) (fun a => reply false a i))
      (showWith ($ᵗ I) (fun a => reply true a i)) = (Fintype.card I : ℝ≥0∞)⁻¹ := by
  rw [fixed_mass,SampleableType.prEvent_uniformSample]
  simp [Finset.filter_eq']

theorem slots (l : List I) (a : I) (bit : Bool) :
    Allowed (reply bit) a (single a) () l ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨tail,perm,_⟩ := h (a,(),()) (by simp)
    exact perm.mem_iff.mpr List.mem_cons_self
  intro ha q hq
  simp only [support_pure,Set.mem_singleton_iff] at hq
  subst q
  exact ⟨l.erase a,List.perm_cons_erase ha,fun _ _ => trivial⟩

theorem tight [Fintype I] [SampleableType I] [Nonempty I] :
    cost (Finset.univ.toList : List I)
      (fun i => tv (showWith ($ᵗ I) (fun a => reply false a i))
        (showWith ($ᵗ I) (fun a => reply true a i))) = 1 := by
  simp only [cost,fixed_uniform]
  rw [List.map_const', List.sum_replicate]
  simp [nsmul_eq_mul,ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

end Socket.Credential.Session.Visible.Selection
