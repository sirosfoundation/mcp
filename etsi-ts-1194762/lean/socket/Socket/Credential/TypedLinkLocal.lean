-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedLinkGame

/-! # Uniform local simulation after public setup

Local errors may depend on the visible parameters. For fixed good
parameters they must cover every true local statement chosen after
seeing them. The hybrid first replaces the individual proofs, holding
the openings fixed. Only then does it replace the commitments. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Session Session.Visible
variable (d : Description)

structure Rates where
  auth : ℝ≥0∞
  plugin : Fin d.P → ℝ≥0∞
  hidden : Fin d.N → ℝ≥0∞

noncomputable def Rates.total (e : Rates d) :=
  (e.auth + ∑ p, e.plugin p) + ∑ j, e.hidden j

structure At (h : Params d) (e : Rates d) : Prop where
  core : ∀ x w, credential d.c d.verify h.1 x w →
    tv (d.core.prove (h.2 0) h.1 x w) (d.core.simulate (h.2 0) h.1 x) ≤ e.auth
  plugin : ∀ p x w, predicate d.c d.phi p h.1 x w →
    tv ((d.plugins p).prove (h.2 p.succ) h.1 x w)
      ((d.plugins p).simulate (h.2 p.succ) h.1 x) ≤ e.plugin p
  hide : ∀ j (m : d.F), tv (d.c.apply h.1 m <$> d.c.coins h.1)
    ((d.c.withDummy d.dummy).dummy h.1) ≤ e.hidden j

variable (h : Params d) (e : Rates d)
    (q : Query d) (b : Bool)

def withPublic (v : Fin d.N → d.G) : ProbComp (Output d) := do
  let cd ← d.core.simulate (h.2 0) h.1 (coreInput q.statement q.issuer v)
  let rest ← packages (Y := d.Y)
    (fun p => (d.plugins p).simulate (h.2 p.succ) h.1 (predicateInput q.statement p v))
  pure (v,Fin.cons (α := Slots d.Y₀ d.Y) cd rest)

def prepared := d.c.vector h.1 ((q.holder b).1 ∘ q.statement.committed)

/-- Conditional on the original openings and their commitments. -/
theorem individual (good : At d h e) (ρ : Fin d.N → d.R) :
    let w := q.holder b
    let z := q.statement
    let v := prepared d h q b ρ
    tv (do
      let cd ← d.core.prove (h.2 0) h.1 (coreInput z q.issuer v) (w.1,w.2.1,ρ)
      let rest ← packages (Y := d.Y) (fun p =>
        (d.plugins p).prove (h.2 p.succ) h.1 (predicateInput z p v)
          ((fun j => (w.1 (z.committed (z.pick p j)), ρ (z.pick p j))),w.2.2 p))
      pure (v,Fin.cons (α := Slots d.Y₀ d.Y) cd rest))
      (withPublic d h q v) ≤ e.auth + ∑ p, e.plugin p := by
  obtain ⟨auth,disclosed,preds⟩ := q.ok b
  dsimp only [withPublic]
  refine distance_bind _ _ _ _ (good.core _ _ ⟨auth,disclosed,fun _ => rfl⟩) (fun cd => ?_)
  refine (postprocess _ _ (fun rest => pure (_,Fin.cons (α := Slots d.Y₀ d.Y) cd rest))).trans ?_
  exact packages_distance _ _ e.plugin fun p => good.plugin p _ _ ⟨fun _ => rfl,preds p⟩

theorem single_simulation (good : At d h e) :
    tv (respond d b h q) (simulated d h q) ≤ e.total := by
  let : MeasurableSpace (Output d) := ⊤
  let k := withPublic d h q
  let B := (prepared d h q b <$> d.c.tape d.N h.1) >>= k
  refine (measureETVDist_triangle _ B _).trans (add_le_add ?_ ?_)
  · simp only [B,bind_map_left,Function.comp_def,respond,Description.protocol,
      algorithms,present]
    rw [← zero_add (e.auth + ∑ p, e.plugin p)]
    exact distance_bind _ _ _ _ (distance_self _).le (individual d h e q b good)
  · refine (postprocess _ _ k).trans ?_
    exact (d.c.withDummy d.dummy).vector_hiding h.1
      ((q.holder b).1 ∘ q.statement.committed) e.hidden (fun j => good.hide j _)

theorem one_after_setup (good : At d h e) :
    tv (respond d false h q) (respond d true h q) ≤ 2*e.total := by
  let : MeasurableSpace (Output d) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (simulated d h q) _).trans
    (add_le_add (single_simulation d h e q false good)
      ((measureETVDist_comm _ _).trans_le (single_simulation d h e q true good)))

variable {S : Type} (play : Play d S) (start : Params d → S)

/-- The observer may choose as many calls as the visible setup
allows, subject to finite lengths. This charges the average of the
uniform error times the actual length for that setup. -/
theorem adaptive (loss : Params d → Rates d)
    (ok : ∀ a ∈ support d.protocol.setup, At d a (loss a)) :
    tv (experiment d play start false) (experiment d play start true) ≤
      Session.average d.protocol.setup (fun a => (play a).length * (2*(loss a).total)) :=
  perSetup d play start _ (fun a ha r => one_after_setup d a _ r (ok a ha))

/-- Charge bad setup once, even if an observer makes many requests.
On good setup a single uniform bound suffices across all statements. -/
theorem except_bad (bad : Params d → Prop) (n : ℕ)
    (limit : ∀ a ∈ support d.protocol.setup, ¬bad a → (play a).length ≤ n)
    (ok : ∀ a ∈ support d.protocol.setup, ¬bad a → At d a e) :
    tv (experiment d play start false) (experiment d play start true) ≤
      Pr{let a ← d.protocol.setup}[bad a] +
        (n * (2*e.total)) * Pr{let a ← d.protocol.setup}[¬bad a] := by
  let : MeasurableSpace (Params d) := ⊤
  let : MeasurableSpace (View d S) := ⊤
  let : MeasurableSpace (History S Unit (Query d) (Output d)) := ⊤
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete]
  unfold experiment interact showWith tv
  refine measureETVDist_bind_bind_le_of_bad _ _ _ Measurable.of_discrete
    Measurable.of_discrete (bad := {a | bad a}) MeasurableSet.of_discrete _
    (ae_evalDist_of_forall_mem_support d.protocol.setup (fun a ha safe => ?_))
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
  refine (atSetup d a (2*e.total) (fun r => one_after_setup d a e r (ok a ha safe))
    (play a) (start a)).trans ?_
  exact mul_le_mul_left (Nat.cast_le.mpr (limit a ha safe)) _

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion
