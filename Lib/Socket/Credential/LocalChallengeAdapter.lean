-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalChallenge
import Socket.Credential.SelectedKnowledge

/-! # Projecting a chosen presentation into an individual proof game

The projected prover generates the other parameters itself. Its tape
consists of those draws and the full prover's original tape. The local
extractor is given no additional public input. A public adapter maps
its concrete output back to the required opening and witness type. -/

namespace Socket.Credential.Disclosure.Abstract.Selected

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)


/-- The selected index determines the slot statement. Context, key and
ordered commitments must be included wherever required by its proof.
The witness transformation gets the public index and the returned
witness only. -/
structure Adapter (i : Fin (P+1)) {X W : Type} (f : Individual.Task U (S i) X (Y i) W) where
  statement : I → PK → (Fin N → G) → X
  decode : ∀ x, W → Evidence (m.request x) R i
  params : ∀ u, f.setup u = k.params u i
  accept : ∀ u a x pk v y,
    checks (m.request x) (m.system x) u pk i a v y →
    f.check u a (statement x pk v) y
  sound : ∀ u x pk v w,
    f.relation u (statement x pk v) w →
    Local (m.request x) c u pk i v (decode x w).1 (decode x w).2

namespace Adapter

variable {m c} {i : Fin (P+1)} {X W : Type}
    {f : Individual.Task U (S i) X (Y i) W} (a : Adapter m c i f)
    (r : Individual.Extractor U (S i) (Parameters Z × T) W)

def prover : Individual.Prover U (S i) X (Y i) (Parameters Z × T) where
  coins := do
    let v ← packages k.draw
    Prod.mk v <$> b.coins
  choose u h t :=
    let o := b.prove u (k.install u i h t.1) t.2
    (a.statement o.index o.issuer o.commitments,o.proofs i)

def reader : Reader m T i :=
  fun u h v t x => Option.map (a.decode x) <$> r u h (v,t)

def expand (z : U × S i × (Parameters Z × T) × Option W) : Projected m b i :=
  let v := (z.1,k.install z.1 i z.2.1 z.2.2.1.1,z.2.2.1.2)
  ⟨v,z.2.2.2.map (a.decode (sent b v).index)⟩

theorem experiment :
    challenged m c b i (a.reader r) =
      a.expand b <$> f.trial c.setup (a.prover b) r := by
  simp only [challenged,Individual.Task.trial,prover,reader,a.params,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem accepted_miss (z : U × S i × (Parameters Z × T) × Option W)
    (h : missed m c b i (a.expand b z)) : f.bad (a.prover b) z := by
  let v := (z.1,k.install z.1 i z.2.1 z.2.2.1.1,z.2.2.1.2)
  let o := sent b v
  constructor
  · have H := h.1
    change checks (m.request o.index) (m.system o.index) z.1 o.issuer i
      (k.install z.1 i z.2.1 z.2.2.1.1 i) o.commitments (o.proofs i) at H
    rw [k.given] at H
    exact a.accept _ _ _ _ _ _ H
  · rintro ⟨w,ok,valid⟩
    refine h.2 ⟨a.decode o.index w,?_,a.sound z.1 o.index o.issuer o.commitments w valid⟩
    exact congrArg (Option.map (a.decode o.index)) ok

theorem transfer :
    localError m c b i (a.reader r) ≤ f.error c.setup (a.prover b) r := by
  rw [localError,a.experiment,prEvent_map]
  exact prEvent_mono _ _ _ (a.accepted_miss b)

end Adapter

end Socket.Credential.Disclosure.Abstract.Selected
