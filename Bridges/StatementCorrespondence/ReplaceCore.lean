import Bridges.StatementCorrespondence.CoreRoutes
import Spec.Reuse.ReplaceCore
import Socket.Credential.MatrixCore

namespace Bridges.CoreChange
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open Shared
variable (d : Description) (k : Core d) (g : PublicSampler.Law d)
    (h : PublicSampler.Law (install d k))
local notation "D" => (install d k)

def questions : Spec.Counterparts d.P where
  Request := Stmt d
  OldKey := d.PK
  NewKey := k.PK
  Old := Visible.Witness d
  New := Visible.Witness D
  Front := d.U × (Fin d.N → d.G)
  oldValid x pk := d.task.relation () (x,pk)
  newValid x pk := (D).task.relation () (x,pk)
  intact x t y j := t.2.2 j = y.2.2 j ∧ ∀ l,
    t.1 (x.committed (x.pick j l)) = y.1 (x.committed (x.pick j l))
  family j := view (pluginSystems d.c d.phi d.plugins j).proof
  oldCommit x t := d.c.shownVector (t.1 ∘ x.committed)
  newCommit x t := d.c.shownVector (t.1 ∘ x.committed)
  oldSim := g.output
  newSim := h.output

def comparison : Spec.Exchange d.P where
  old := view (PublicSampler.protocol d g)
  head := view (coreSystem d.c k.verify k.prove).proof
  installed := view (PublicSampler.protocol D h)
  coverage := questions d k g h

theorem cover_iff (μ ν : ℝ≥0∞) :
    (questions d k g h).Cover μ ν ↔
    ∀ x key y, (D).task.relation () (x,key) y →
      ∃ old t pay δ, d.task.relation () (x,old) t ∧
        Agrees d x t.1 t.2.2 y.1 y.2.2 pay ∧ Simulates d pay δ ∧
        Pays d pay δ + commitmentTV d x t.1 y.1 + Pays d pay δ ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν := Iff.rfl

theorem replacement (a : PrefixView.CoreRules D) (b : Family.Admissible d)
    (permit : Family.Permitted d) (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Join.Policy D)
    (F c ε δ μ ν α η β : ℝ≥0∞) (s : ℕ) :
    Spec.ReplaceCore (comparison d k g h)
      (Replacement.pair D a b permit target i w v read) F c ε δ μ ν α η β s := by
  intro earlier safe privateOld privateCore cover req
  obtain ⟨hl,hr⟩ := partialReuse d k g h F c ε δ μ ν earlier safe privateOld privateCore
    ((cover_iff d k g h μ ν).mp cover)
  exact ⟨hl,hr,Proofs.joint _ (Replacement.justified D a b permit target i w v read)
    α η β s req⟩

theorem issued (b : Family.Admissible d) (permit : Family.Permitted d)
    (α η β : ℝ≥0∞) (i : Issue.Issuer D) (w : Issue.Wallet D i)
    (v : PrefixView.Exposure D i w) (a : PrefixView.CoreRules D) (read : Join.Policy D)
    (s : ℕ) :
    (Replacement.link D a b permit (fun _ _ => True) read).Closed (PrefixView.client D i w v) →
    (coreGame D a).Knowledge α → (familyGame d b).Knowledge η → (binding d permit).Secure β →
    (live D i w).calls s → (issuedClient D i w v read).Logged (α + (η + β)) s := by
  intro closed core family ok cap
  exact Proofs.fromPrefix (accounting D i w) (faithfulReader D i w v read)
    (Proofs.recoverAt _ (Replacement.sound D) (Replacement.aligned D a b permit
      (fun _ _ => True) read) _ α η β closed core family ok) cap

end
end Bridges.CoreChange
