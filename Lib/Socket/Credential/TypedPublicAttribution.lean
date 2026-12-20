-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicPrefix

/-! # Joining a returned public witness to live successful issuance

The joint reader receives only the public proof setup, public issuer
key, the wallet's pre-nonce phase output and the nonce. Authentication
on any vector outside the successful log directly gives a forgery.
The issuer's private randomness is never reconstructed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable (e : Reader d i p)

def forget (w : Certificate d) : Cred d := (w.1,w.2.1,w.2.2.2)

def core : CoreReader d i p :=
  fun pk h u n => Option.map (forget d) <$> e h (pk,u,n)

def projected (z : Audit d i p) : Sample d i p := (z.1,z.2.map (forget d))

theorem trial_eq :
    trial d i p (core d i p e) = projected d i p <$> audit d i p e := by
  simp only [trial,audit,core,invoke,map_bind,Functor.map_map,projected]
  rfl

theorem credit :
    advantage d i p (core d i p e) =
      Pr{let z ← audit d i p e}[forgery d i (deliver d i p (projected d i p z))] := by
  rw [advantage_eq,trial_eq,prEvent_map]

/-- The issued vector, an authentication, every predicate witness
and all openings are in the output. The policy and log checks are
internal to the experiment. No signature byte equality is needed. -/
def recorded (z : Audit d i p) : Prop :=
  ∃ w, z.2 = some w ∧ checked d i p (publicPart d i p z) w ∧
    w.1 ∈ z.1.2.1.2.2 ∧ i.allows (key d i p z.1) w.1 = true ∧
    ∃ tape a, (i.sign z.1.2.1.1 tape w.1).1 = some a

def fails (z : Audit d i p) : Prop :=
  accepts d i p z.1 ∧ ¬ recorded d i p z

theorem supports (z : Audit d i p) (h : recorded d i p z) :
    ∃ a, explains d i p z.1 a := by
  obtain ⟨w,_,⟨good,opens⟩,mem,allowed,_⟩ := h
  exact ⟨w.1,mem,allowed,w.2.1,w.2.2.1,good,w.2.2.2,opens⟩

theorem alternatives (z : Audit d i p) (hz : z ∈ support (audit d i p e))
    (h : fails d i p z) :
    miss d i p (publicPart d i p z) ∨ forgery d i (deliver d i p (projected d i p z)) := by
  have reach : z.1 ∈ support (play d i p) := by
    rw [← support_eq_of_evalDistEq (marginal d i p e),support_map]
    exact ⟨z,hz,rfl⟩
  apply or_iff_not_imp_left.mpr
  intro ok
  have found : ∃ w, z.2 = some w ∧ checked d i p (publicPart d i p z) w := by
    by_contra absent
    exact ok ⟨h.1.2,absent⟩
  obtain ⟨w,hw,good⟩ := found
  refine ⟨w.1,w.2.1,?_,good.1.1,fun mem => ?_⟩
  · change (z.2.map (forget d)).map (signed d) = _
    rw [hw]
    rfl
  · exact h.2 ⟨w,hw,good,mem,live d i p _ reach w.1 mem⟩

noncomputable def failure := Pr{let z ← audit d i p e}[fails d i p z]

theorem noRecord : win d i p ≤ failure d i p e := by
  rw [win,← (marginal d i p e).prEvent_eq,prEvent_map,failure]
  exact prEvent_mono _ _ _ (fun z hz => ⟨hz.1,fun h => hz.2 (supports d i p z h)⟩)

theorem loss :
    failure d i p e ≤
      Pr{let z ← audit d i p e}[miss d i p (publicPart d i p z)] +
        advantage d i p (core d i p e) := by
  rw [failure,credit]
  exact (prEvent_mono_of_support _ _ _ (alternatives d i p e)).trans (prEvent_or_le _ _ _)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView
