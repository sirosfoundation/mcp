-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFormatsRead

/-! # Exercise earlier whole-reader transfer with an explicit conversion -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable {T : Type} (p : Writer fresh T)

def extract (o : Exchange.Relay.Packet fresh) : Option (Cred fresh) :=
  let v : Option Bits := o.2.2 0
  v.map fun (m : Bits) => (m,(o.1.2,m 0),fun _ : Fin 2 => ())

def seed : Seeded fresh T where
  Seed := Unit
  coins := pure ()
  run h t _ := extract (p.choose () h t)

def localRead : Exchange.Relay.Local fresh T :=
  fun _ s v => pure (extract (p.choose () (atCore fresh v.1 s) v.2))

theorem sharedLaw : Realizes fresh (seed p) (localRead p) := by
  intro h t
  have E : atCore fresh (shared fresh h) (h.2 0) = h := by
    refine Prod.ext rfl ?_
    funext j
    cases j using Fin.cases <;> rfl
  unfold localRead
  rw [E]
  simp [seed]

theorem localWorks :
    (cd fresh).error (pure ()) (localProver fresh p) (localRead p) ≤ 0 := by
  rw [← core_error fresh p (seed p) (localRead p) (sharedLaw p)]
  refine le_trans (b := Pr{let _ ← coreTrial fresh p (seed p)}[False]) ?_ (prEvent_false _).le
  simp only [coreTrial,seed,pure_bind]
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun h => mul_le_mul' le_rfl ?_
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun t => mul_le_mul' le_rfl ?_
  let o := p.choose () h t
  have no : ¬ coreMiss fresh p (h,t,extract o) := by
    rintro ⟨⟨m,has,revealed,commitments,_⟩,absent⟩
    refine absent ⟨(m,(o.1.2,m 0),fun _ : Fin 2 => ()),?_,rfl,revealed,fun j => congrFun commitments j⟩
    exact congrArg (Option.map (fun v : Bits => (v,(o.1.2,v 0),fun _ : Fin 2 => ())))
      (show (o.2.2 0 : Option Bits) = some m from has)
  simp [o] at no
  simp [no]

theorem unique (p : Composite.BindingProgram old.U old.F old.R) :
    Pr{let z ← Session.Visible.showWith old.c.setup p}[Win old.c z.1 z.2] ≤ 0 := by
  refine le_trans (prEvent_mono _ _ (fun _ => False) ?_) (prEvent_false _).le
  rintro _ ⟨_,_,hne,heq⟩
  exact hne heq

def earlier := priorRead (Exchange.Relay.prior old alternate convert p (seed p))
def both := Exchange.Bridge.read old alternate p (seed p) (earlier p)

theorem swap :
    Exchange.Relay.fee fresh p (both p) ≤ 0 := by
  have H := Exchange.Bridge.cost old alternate convert p (seed p) (earlier p)
    usable (localRead p) (sharedLaw p)
  have L := H.trans (add_le_add (localWorks p) (add_le_add
    (priorWorks (Exchange.Relay.prior old alternate convert p (seed p))) (unique _)))
  rw [add_zero,add_zero] at L
  exact L

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples
