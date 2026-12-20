-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedBound

/-! Four typed reports to one fixed-issuer challenger. Projection discards
all unrelated data, in particular the DATE opening for the authentication
game. No branch receives a signing transcript from the challenger. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg : Type} (p : Parameters) (x : BLSScalar) (policy : Honest.Policy Msg)
    (A : ClientFor Msg)

def projectClient {T : Type} (f : Option Report → T) (params : Parameters) :
    OracleComp (SignerSpec Msg) T := f <$> A params

theorem project_calls {T : Type} (f : Option Report → T) (s : ℕ)
    (hs : IsQueryBoundP (A p) (fun t => t.isRight = true) s) :
    IsQueryBoundP (projectClient A f p) (fun t => t.isRight = true) s := by
  rwa [projectClient,isQueryBoundP_map_iff]

theorem project_law {T : Type} (f : Option Report → T) :
    challenge p x policy (projectClient A f) =
      (fun z => (f z.1,z.2)) <$> challenge p x policy A := by
  simp only [challenge,projectClient,simulateQ_map,StateT.run_map,Functor.map_map]

def keyOut : Option Report → Option BLSScalar
  | some (.exceptional (.inl y)) => some y
  | _ => none

def zeroOut : Option Report → Option Opening
  | some (.exceptional (.inr hv)) => some hv
  | _ => none

def relationOut : Option Report → Option Opening
  | some (.relation e) => some e
  | _ => none

def authOut : Option Report → Option Credential
  | some (.credential w _) => some w
  | _ => none

def KeyWin (o : Option BLSScalar) : Prop :=
  ∃ y, o = some y ∧ y • p.issuerBase = p.issuer

def ZeroWin (o : Option Opening) : Prop :=
  ∃ hv, o = some hv ∧ p.constantPoint + hv.1 • p.holderBase + hv.2 • p.attributeBase = 0

def RelationWin (o : Option Opening) : Prop :=
  ∃ e, o = some e ∧ PedTest p e

def AuthWin (o : Option Credential) (log : Log Msg) : Prop :=
  ∃ w, o = some w ∧ FreshPair p x log w

noncomputable def keyAdv : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy (projectClient A keyOut)}[KeyWin p z.1]

noncomputable def zeroAdv : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy (projectClient A zeroOut)}[ZeroWin p z.1]

noncomputable def relationAdv : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy (projectClient A relationOut)}[RelationWin p z.1]

noncomputable def authAdv : ℝ≥0∞ :=
  Pr{let z ← challenge p x policy (projectClient A authOut)}[AuthWin p x z.1 z.2]

private theorem split_event {α : Type} (T : ProbComp α) (W E R : α → Prop)
    (eq : ∀ a, W a ↔ E a ∨ R a) (sep : ∀ a, E a → ¬ R a) :
    Pr{let a ← T}[W a] = Pr{let a ← T}[E a] + Pr{let a ← T}[R a] := by
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not T W E]
  apply congrArg₂ (· + ·)
  · exact prEvent_congr _ _ _ (fun a =>
      ⟨And.right,fun e => ⟨(eq a).mpr (.inl e),e⟩⟩)
  · exact prEvent_congr _ _ _ (fun a =>
      ⟨fun h => ((eq a).mp h.1).resolve_left h.2,fun r =>
        ⟨(eq a).mpr (.inr r),fun e => sep a e r⟩⟩)

/-- Exact equality of advantages, with no union loss. Each summand is
a real projection of the submitted output with the same signing budget. -/
theorem advantage_eq :
    advantage p x policy A =
      keyAdv p x policy A + (zeroAdv p x policy A +
        (relationAdv p x policy A + authAdv p x policy A)) := by
  unfold advantage keyAdv zeroAdv relationAdv authAdv
  simp only [project_law,prEvent_map]
  let T := challenge p x policy A
  let Z := fun z : Option Report × Log Msg => ZeroWin p (zeroOut z.1)
  let R := fun z : Option Report × Log Msg => RelationWin p (relationOut z.1)
  let U := fun z : Option Report × Log Msg => AuthWin p x (authOut z.1) z.2
  rw [← split_event T (fun z => R z ∨ U z) R U (fun _ => Iff.rfl) (by
    rintro ⟨_ | (_ | _ | _),l⟩ <;> simp [R,U,RelationWin,AuthWin,relationOut,authOut])]
  rw [← split_event T (fun z => Z z ∨ R z ∨ U z) Z (fun z => R z ∨ U z)
    (fun _ => Iff.rfl) (by
      rintro ⟨_ | (_ | (_ | _) | _),l⟩ <;>
        simp [Z,R,U,ZeroWin,RelationWin,AuthWin,zeroOut,relationOut,authOut])]
  refine split_event T _ (fun z => KeyWin p (keyOut z.1)) (fun z => Z z ∨ R z ∨ U z) ?_ ?_
  all_goals
    rintro ⟨_ | (_ | (_ | _) | _),l⟩ <;>
      simp [Z,R,U,KeyWin,ZeroWin,RelationWin,AuthWin,keyOut,zeroOut,relationOut,authOut,
        Wins,Bases.tests,profile,-Prod.exists]

end DeviceBinding.SharpDate.Keyed
