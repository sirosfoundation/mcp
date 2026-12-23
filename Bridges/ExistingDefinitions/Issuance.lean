import Bridges.ExistingDefinitions.Games
import Proofs.Recovery.Issuance

namespace Bridges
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

variable (d : Description) (i : Issue.Issuer d) (w : Issue.Wallet d i)
open Issue.PrefixView

def live : Spec.Issuance where
  Run := Issue.Run d i w
  Answer := PrefixView.Answer d
  Reader := PrefixView.Reader d i w
  original := Issue.play d i w
  audit := PrefixView.audit d i w
  unsupported := Issue.unsupported d i w
  missing z := PrefixView.miss d i w (PrefixView.publicPart d i w z)
  failed := PrefixView.fails d i w
  forgery z := Issue.forgery d i (Issue.deliver d i w (PrefixView.projected d i w z))
  advantage e := Issue.advantage d i w (PrefixView.core d i w e)
  calls s := ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s
  charged e s := ∀ pk, IsQueryBoundP (Issue.forger d i w (PrefixView.core d i w e) pk)
      (fun u => u.isRight = true) s

theorem logged_iff (ε : ℝ≥0∞) (s : ℕ) (e : PrefixView.Reader d i w) :
    (live d i w).Logged ε s e ↔ Join.Logged d i w ε s e := Iff.rfl

theorem accounting : (live d i w).Accounting := by
  intro e
  exact ⟨PrefixView.marginal d i w e,
    fun z h => ⟨h.1,fun r => h.2 (PrefixView.supports d i w z r)⟩,
    PrefixView.alternatives d i w e,PrefixView.credit d i w e,
    fun s => Issue.calls d i w _ s⟩

variable (v : PrefixView.Exposure d i w)

def exposure : Spec.Prefix (Params d) (Issue.Visible d i w) v.Seed :=
  ⟨v.coins,v.showAt,v.restore⟩

theorem faithful : (exposure d i w v).Faithful (stateAt d i w) (exposed d i w) := v.law

def earlyData (drawn : ProbComp (Issue.Visible d i w)) :
    Spec.Prefix (Params d) (Issue.Visible d i w) (Issue.Visible d i w) :=
  Spec.Prefix.early drawn

theorem earlyFaithful (b : Issue.Early d i w) :
    (earlyData d i w (exposed d i w <$> draw d i w b)).Faithful
      (stateAt d i w) (exposed d i w) :=
  faithful d i w (PrefixView.early d i w b)

def issuedClient (keep : Join.Policy d) :
    Spec.PrefixClient (openedGame d (fun _ _ => True) keep) (live d i w) where
  Seed := v.Seed
  client := PrefixView.client d i w v
  restore := PrefixView.reader d i w v

theorem faithfulReader (keep : Join.Policy d) :
    (issuedClient d i w v keep).Faithful := fun e => Relay.Issued.readerLoss_eq d i w v e

end
end Bridges
