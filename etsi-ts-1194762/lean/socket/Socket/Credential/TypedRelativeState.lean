-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeParameter

/-! # Charging a setup-dependent signing prefix once

The projected prover obtains a private input from a distribution
indexed by the common commitment parameters. The original wallet
may use its entire public setup. A discrepancy in reconstructing the
auxiliary coins is measured jointly with setup and the visible state.
Every component uses the same reconstruction. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

structure Plan where
  Seed : Type
  coins : d.U → ProbComp Seed
  showAt : Params d → Seed → Visible d i p
  restore : Params d → Visible d i p → ProbComp Seed

variable (v : Plan d i p)

abbrev Inputs := Params d × Visible d i p × v.Seed

noncomputable def rebuilt : ProbComp (Inputs d i p v) := do
  let z ← play d i p
  let a := exposed d i p z.2
  let t ← v.restore z.1 a
  pure (z.1,a,t)

noncomputable def shadow : ProbComp (Inputs d i p v) := do
  let h ← setup d
  let t ← v.coins h.1
  pure (h,v.showAt h t,t)

noncomputable def fee : ℝ≥0∞ :=
  Session.tv (rebuilt d i p v) (shadow d i p v)

def Exact : Prop :=
  ∀ h, (do let s ← stateAt d i p h
           let t ← v.restore h (exposed d i p s)
           pure (exposed d i p s,t)) =ᵈ
      (do let t ← v.coins h.1
          pure (v.showAt h t,t))

theorem exact_fee (ok : Exact d i p v) : fee d i p v = 0 := by
  let : MeasurableSpace (Inputs d i p v) := ⊤
  refine (measureETVDist_eq_zero_iff _ _).mpr (EvalDistEq.evalDist_eq ?_)
  rw [rebuilt,before_law,shadow,bind_assoc]
  refine EvalDistEq.bind_right _ fun h => ?_
  have H := (ok h).map (Prod.mk h)
  simpa only [map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind] using H

def client : (enlarge d v.coins).point.Writer Unit where
  coins := pure ()
  choose _ h _ :=
    let params := (h.1.1,h.2)
    let a := v.showAt params h.1.2
    let o := p.after a.1 params a.2.1 a.2.2
    ((o.1,a.1),o.2)

abbrev Procedure := Params d → v.Seed → ProbComp (PrefixView.Answer d)
variable (g : Procedure d i p v)

def reader : PrefixView.Reader d i p :=
  fun h a => v.restore h a >>= g h

def finish (x : Inputs d i p v) : ProbComp (PrefixView.PublicTrial d i p) := do
  let a ← g x.1 x.2.2
  pure (x.1,x.2.1,a)

theorem reader_law :
    PrefixView.publicPart d i p <$> PrefixView.audit d i p (reader d i p v g) =
      (rebuilt d i p v >>= finish d i p v g) := by
  simp only [PrefixView.publicPart,PrefixView.audit,reader,rebuilt,finish,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]

theorem reader_fee :
    PrefixView.readerLoss d i p (reader d i p v g) ≤
      Pr{let z ← shadow d i p v >>= finish d i p v g}[PrefixView.miss d i p z] +
      fee d i p v := by
  let : MeasurableSpace (PrefixView.PublicTrial d i p) := ⊤
  rw [PrefixView.readerLoss,← prEvent_map,reader_law]
  exact (prEvent_le_prEvent_add_measureETVDist _ _ (PrefixView.miss d i p)
    Measurable.of_discrete).trans (add_le_add le_rfl (Session.postprocess _ _ _))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative
