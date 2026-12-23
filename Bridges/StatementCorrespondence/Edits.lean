import Spec.Reuse.Predicates
import Bridges.StatementCorrespondence.ExtraRoutes
import Socket.Credential.MatrixAdd

namespace Bridges.Edits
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

open Increment
variable (d : Description) (e f : Extra d)
local notation "O" => (Increment.install d e)
local notation "Nw" => (Increment.install d f)

def extension (old : Spec.View) : Spec.Extension where
  previous := old
  added := view (extraSystem d f).proof
  finalView := view (Nw).protocol
  setup := d.c.setup

def restrictTo (n : Description) (request : Stmt n × n.PK → Stmt d × d.PK)
    (witness : Visible.Witness n → Visible.Witness d) :
    Spec.Projection (view (O).protocol) (view n.protocol) where
  CommonStatement := Stmt d × d.PK
  CommonWitness := Visible.Witness d
  oldCommon := id
  oldRequest x := (prior d e x.1,x.2)
  newRequest := request
  oldWitness := before d e
  newWitness := witness

theorem covers_iff (n : Description) (request : Stmt n × n.PK → Stmt d × d.PK)
    (witness : Visible.Witness n → Visible.Witness d) :
    (restrictTo d e n request witness).Covers ↔
      ∀ x pk w, n.task.relation () (x,pk) w →
        CoveredAt d e (request (x,pk)).1 (request (x,pk)).2 (witness w) := by
  constructor
  · intro h x pk w ok
    obtain ⟨⟨z,key⟩,t,valid,eq,wit⟩ := h () (x,pk) w ok
    have hh : (prior d e z,key) = request (x,pk) := eq
    have hk : key = (request (x,pk)).2 := congrArg Prod.snd hh
    subst key
    exact ⟨z,t,valid,congrArg Prod.fst hh,wit⟩
  · rintro h ⟨⟩ ⟨x,pk⟩ w ok
    obtain ⟨z,t,valid,eq,wit⟩ := h x pk w ok
    exact ⟨(z,(request (x,pk)).2),t,valid,
      Prod.ext eq (rfl : (request (x,pk)).2 = _),wit⟩

def change := restrictTo d e Nw (fun z => (prior d f z.1,z.2)) (before d f)
def drop := restrictTo d e d id id

theorem change_iff : (change d e f).Covers ↔ CoversChange d e f :=
  covers_iff d e Nw (fun z => (prior d f z.1,z.2)) (before d f)

theorem drop_iff : (drop d e).Covers ↔
    ∀ x pk w, d.task.relation () (x,pk) w → CoveredAt d e x pk w :=
  covers_iff d e d id id

section
variable (adm : Accepts d) (keep : Join.Policy d)
    (a : ExtraRules d f) (permit : BindingClass d)
    (target : PublicRules (Increment.install d f)) (i : Issue.Issuer (Increment.install d f))
    (w : Issue.Wallet (Increment.install d f) i) (v : PrefixView.Exposure (Increment.install d f) i w)
    (read : Join.Policy (Increment.install d f))
local notation "pairAt" => Extend.pair d f adm keep a permit target i w v read

theorem add (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) :
    Spec.AddPredicate (extension d f (view d.protocol)) pairAt F γ ε σ α δ β s := by
  intro old privateOld ok sim hf hg req
  refine ⟨conditional d f F γ old ok hf hg,?_,Proofs.joint _
    (Extend.justified d f adm keep a permit target i w v read) α δ β s req⟩
  rintro ⟨⟩ ⟨x,pk⟩ y h
  exact onSupport d f x pk y ε σ h (privateOld () _ _ (prior_valid d f x pk y h)) sim

theorem replace (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) :
    Spec.ReplacePredicate (extension d f (view (O).protocol)) (change d e f)
      pairAt F γ ε σ α δ β s := by
  intro cover old privateOld ok sim hf hg req
  have hc := (change_iff d e f).mp cover
  exact ⟨changeFailure d e f F γ old hc ok hf hg,
    changeOnSupport d e f ε σ privateOld hc sim, Proofs.joint _
      (Extend.justified d f adm keep a permit target i w v read) α δ β s req⟩
end

section
variable (target : PublicRules d) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
def retained : Spec.Retention where
  publicGame := game d.task (pure ()) target
  opened := stronger d target
  forget := eraseOpening d target
  issuer := live d i w
  prefixClient := ⟨v.Seed,PrefixView.client d i w v,PrefixView.reader d i w v⟩

theorem remove (F ε α : ℝ≥0∞) (s : ℕ) :
    Spec.RemovePredicate (view (O).protocol) (view d.protocol) (drop d e)
      (retained d target i w v) F ε α s := by
  intro old prev cover earlier projected cap
  have h := (drop_iff d e).mp cover
  obtain ⟨_,_,logged⟩ := Proofs.fromPrefix (p := (retained d target i w v).prefixClient)
    (accounting d i w) (fun e => Relay.Issued.readerLoss_eq d i w v e)
    (earlier _ _ projected) cap
  exact ⟨removeFailure d e F old h,removePrivacy d e ε prev h,
    selected d target α earlier,_,logged⟩
end

end
end Bridges.Edits
