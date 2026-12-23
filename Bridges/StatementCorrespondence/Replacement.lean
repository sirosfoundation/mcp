import Bridges.ExistingDefinitions.Comparison
import Proofs.Recovery.Join

namespace Bridges.Replacement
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

variable (d : Description)
open Family

/-- The two tests and the two public algorithms before any use of I200. -/
def plan : Plan d (Option (Cred d)) (Option (Family.Witness d)) where
  leftBad h o x :=
    d.core.check h.1 (h.2 0) (coreInput o.1.1 o.1.2 o.2.1) (o.2.2 0) ∧
      ¬ ∃ w, x = some w ∧ opened d h o w
  rightBad h o y := checks d h.1 (shared d h).2 (fromPacket d o) ∧
    ¬ ∃ r, y = some r ∧ reads d h.1 (fromPacket d o) r
  combine _ := result d
  detect := Family.report d

theorem samePlan : plan d = erase d (rule d) := rfl
theorem sound : (Plan.casesOf d (plan d)).Sound := erase_sound d (rule d)

variable (a : PrefixView.CoreRules d) (b : Family.Admissible d) (permit : Permitted d)
    (adm : Accept d) (keep : Join.Policy d)

def link : Spec.Installation (coreGame d a) (familyGame d b) (Bridges.openedGame d adm keep)
    (binding d permit) where
  cmp := Plan.casesOf d (plan d)
  LSeed T := Common d × T
  RSeed T := d.S₀ × T
  left _ := localProver d
  right _ := familyProver d
  read _ p l r := Bridges.read d p (lp d l) (rp d r) (plan d)
  report _ p l r := Bridges.report d p (lp d l) (rp d r) (plan d)
  sample _ p l r := sample d p (lp d l) (rp d r)

local notation "linkAt" => (link d a b permit adm keep)

theorem aligned : (linkAt).Aligned := by
  intro T q l r
  have E := scores d q (lp d l) (rp d r) (rule d)
  exact ⟨(coreFee d q l).symm.trans E.1, (familyFee d q r).symm.trans E.2.1, E.2.2⟩

theorem eligible {T} (q : Writer d T) :
    (linkAt).Closed q ↔ Closed d q a b permit keep :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.core,h.family,h.binding,h.reader⟩⟩

/- A replacement can change its public key, credentials, proof types and setup.
The family game is literally unchanged. No old authentication assumption. -/
variable (k : Core d)
local notation "D" => (install d k)
variable (x : PrefixView.CoreRules (install d k)) (out : Join.Policy (install d k))

theorem contract {T} (q : Writer D T) (α η β : ℝ≥0∞) :
    (link D x b permit (fun _ _ => True) out).RecoverAt q α η β ↔
      (Closed D q x b permit out → (cd D).Knowledge (pure ()) x α →
        (Family.openedGame d).Knowledge (pure ()) b η → Composite.Secure d.c permit β →
        Join.Certified D out (α + (η + β)) q) := by
  have e := eligible D x b permit (fun _ _ => True) out q
  exact ⟨fun h c => h (e.mpr c),fun h c => h (e.mp c)⟩

theorem replacement {T} (q : Writer D T) (α η β : ℝ≥0∞) :
    Closed D q x b permit out → (cd D).Knowledge (pure ()) x α →
      (Family.openedGame d).Knowledge (pure ()) b η → Composite.Secure d.c permit β →
      Join.Certified D out (α + (η + β)) q :=
  (contract d b permit k x out q α η β).mp
    (Proofs.recoverAt (link D x b permit (fun _ _ => True) out) (sound D) (aligned D _ _ _ _ _) q α η β)

end
end Bridges.Replacement
