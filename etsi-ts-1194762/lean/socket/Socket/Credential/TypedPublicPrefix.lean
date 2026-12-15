-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssuePrefix

/-! # Reducing issued knowledge to ordinary local games

A local prover can sample the issuer's public key, the state returned
to the wallet after issuing and the fresh verifier nonce as a joint
private input. The issuer secret and the full signing log are absent.
The prover class must admit this representation of the tape. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

/-- This condition is automatic if the pre-nonce wallet ignores the
proof parameters. More generally the visible state need only admit
an exact simulation with publicly reconstructible auxiliary coins. -/
structure Exposure where
  Seed : Type
  coins : ProbComp Seed
  showAt : Params d → Seed → Visible d i p
  restore : Params d → Visible d i p → ProbComp Seed
  law : ∀ h,
    (do let s ← stateAt d i p h
        let t ← restore h (exposed d i p s)
        pure (exposed d i p s,t)) =ᵈ
      (do let t ← coins
          pure (showAt h t,t))

noncomputable def early (b : Early d i p) : Exposure d i p where
  Seed := Visible d i p
  coins := exposed d i p <$> draw d i p b
  showAt _ := id
  restore _ := pure
  law h := by
    simp only [early_law d i p b,pure_bind,bind_map_left,id]
    rfl

abbrev Certificate := Values d × d.A × Parameters d.Aux × (Fin d.N → d.R)
abbrev Answer := Option (Certificate d)
abbrev Reader := Params d → Visible d i p → ProbComp (Answer d)
abbrev Audit := Run d i p × Answer d
abbrev PublicTrial := Params d × Visible d i p × Answer d

def publicPart (z : Audit d i p) : PublicTrial d i p :=
  (z.1.1,exposed d i p z.1.2,z.2)

def checked (z : PublicTrial d i p) (w : Certificate d) : Prop :=
  let a := z.2.1
  let o := p.after a.1 z.1 a.2.1 a.2.2
  claim d.verify d.phi o.1 a.1 w.1 w.2.1 w.2.2.1 ∧
    o.2.1 = d.c.vector z.1.1 (w.1 ∘ o.1.committed) w.2.2.2

def acceptsPacket (z : PublicTrial d i p) : Prop :=
  let a := z.2.1
  let o := p.after a.1 z.1 a.2.1 a.2.2
  verifier d.core d.plugins z.1 o.1 a.1 o.2

def miss (z : PublicTrial d i p) : Prop :=
  acceptsPacket d i p z ∧ ¬ ∃ w, z.2.2 = some w ∧ checked d i p z w

noncomputable def audit (e : Reader d i p) : ProbComp (Audit d i p) := do
  let z ← play d i p
  Prod.mk z <$> e z.1 (exposed d i p z.2)

theorem marginal (e : Reader d i p) : Prod.fst <$> audit d i p e =ᵈ play d i p := by
  rw [audit,map_bind]
  refine EvalDistEq.trans ?_ (show play d i p >>= pure =ᵈ play d i p by simp)
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const (e z.1 (exposed d i p z.2)) (pure z)

variable (v : Exposure d i p)

def client : d.point.Writer v.Seed where
  coins := v.coins
  choose _ h t :=
    let a := v.showAt h t
    let o := p.after a.1 h a.2.1 a.2.2
    ((o.1,a.1),o.2)

abbrev Procedure := Params d → v.Seed → ProbComp (Answer d)

variable (g : Procedure d i p v)

def reader : Reader d i p :=
  fun h a => v.restore h a >>= g h

noncomputable def simulated : ProbComp (PublicTrial d i p) := do
  let h ← setup d
  let t ← v.coins
  let y ← g h t
  pure (h,v.showAt h t,y)

theorem public_trial :
    publicPart d i p <$> audit d i p (reader d i p v g) =ᵈ simulated d i p v g := by
  rw [audit,before_law,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun h => ?_
  let cont := fun a : Visible d i p × v.Seed => do
    let y ← g h a.2
    pure (h,a.1,y)
  have H := (v.law h).bind_left cont
  simp only [bind_assoc,pure_bind,cont] at H
  simp only [reader,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,publicPart]
  exact H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView
