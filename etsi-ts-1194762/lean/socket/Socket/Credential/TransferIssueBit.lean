-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TransferBit

/-! # A task witness need not explain the successful issuance

The replacement authenticates either bit. Every well-formed request
still has a witness with the set bit. A wallet first asks the issuer
for a clear bit and requests the set bit on refusal. Only successful
replies reach the log. The credential reader recovers the actual
opening, whereas the whole task can return an unrelated true vector.

We measure the actual derived credential client's advantage for this
wallet. These toy signing methods make no claim of unforgeability
against arbitrary programs. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.TransferBit

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star
open Issue
open MarginalExample (allPrograms)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- On the original side every credential vector from any accepting
run already satisfies the predicate. The standard issuer term is kept
even for arbitrary wallets that never request anything. -/
theorem oldAttribution (i : Issue.Issuer old) (p : Issue.Wallet old i) (e : CoreReader old i p) :
    win old i p ≤ recoveryLoss old i p e ∧
    recoveryLoss old i p e ≤ cdLoss old i p e + Issue.advantage old i p e := by
  refine ⟨win_le old i p e,?_⟩
  rw [recoveryLoss,cdLoss,advantage_eq]
  refine (prEvent_mono_of_support _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro z hz h
  by_cases miss : cdMiss old i p z
  · exact .inl miss
  right
  have found : ∃ w, z.2 = some w ∧ credential old.c old.verify z.1.1.1
      (coreInput (Issue.sent old i p z.1).1 (Issue.key old i p z.1) (Issue.sent old i p z.1).2.1) w := by
    by_contra absent
    exact miss ⟨h.1.2.1,absent⟩
  obtain ⟨w,ret,ok⟩ := found
  refine ⟨w.1,w.2.1,congrArg (Option.map (signed old)) ret,ok.1,fun mem => ?_⟩
  have reach : z.1 ∈ support (Issue.play old i p) := by
    rw [← support_eq_of_evalDistEq (trial_law old i p e),support_map]
    exact ⟨z,hz,rfl⟩
  obtain ⟨allowed,reply⟩ := live old i p _ reach w.1 mem
  refine h.2 ⟨w,ret,mem,allowed,reply,⟨fun _ => (),?_⟩,funext ok.2.2⟩
  exact (valid required _ _ _).mpr ⟨ok.1,ok.1⟩

def rule (free : Bool) : Rule := if free then either else required
abbrev desc (free : Bool) := profile (rule free)

/-- The same key and nonce laws on both sides. A refusal is an actual
issuer response, independently of the public policy. -/
def issuer (free : Bool) : Issue.Issuer (desc free) where
  Key := Bool
  Tape := Unit
  keygen := $ᵗ Bool
  publicKey k := k
  initial _ := pure ()
  sign _ _ m := (if free || m (0 : Fin 1) then some () else none,())
  allows _ _ := true
  Nonce := Bool
  nonce := $ᵗ Bool
  readNonce n := some n

theorem signsExactly (free pk : Bool) (m : Values old) :
    ((issuer free).sign pk () m).1 = some () ↔ (desc free).verify pk m () := by
  change (if free || m (0 : Fin 1) then some () else none) = some () ↔
    rule free pk (m (0 : Fin 1))
  generalize m (0 : Fin 1) = b
  cases free <;> cases b <;> simp [rule,either,required]

abbrev Offers := Issuance.Prefix Bool Unit Unit 1

def sendBit (b : Bool) : OracleComp Offers (Option (Unit × Unit)) :=
  liftM (Offers.query (.inr (values b)))

def requestBit : OracleComp Offers Bool := do
  let a ← sendBit false
  if a.isSome then pure false else do
    let b ← sendBit true
    pure b.isSome

def wallet (free : Bool) : Issue.Wallet (desc free) (issuer free) where
  T := Bool
  before _ _ := requestBit
  after _ h b n := (item n,packetAt h.1 b)

theorem atMostTwo : IsQueryBoundP requestBit (fun u => u.isRight = true) 2 := by
  let charge : Offers.Domain → Prop := fun u => u.isRight = true
  have fee (b : Bool) : IsQueryBoundP (sendBit b) charge 1 :=
    (isQueryBoundP_query_iff charge _ 1).mpr (fun _ => Nat.one_pos)
  refine isQueryBoundP_bind (n := 1) (m := 1) (fee false) ?_
  intro a _
  split
  · exact isQueryBoundP_pure _ _ 1
  · exact isQueryBoundP_bind (n := 1) (m := 0) (fee true)
      (fun _ _ => isQueryBoundP_pure _ _ 0)

variable (free : Bool)
local notation "d" => (desc free)
local notation "i" => (issuer free)
local notation "p" => (wallet free)

/-- The reachable prefix includes exactly the single successful call.
It occurs after a refusal on the old side and immediately on the new. -/
theorem prefixLaw (h : Params d) :
    Issuance.startAt (Issue.signer d i) (Issue.policy d i) (p).before h =
      (fun k : Bool => ((k,!free,[values (!free)]) : Issue.Prefix d i p)) <$> ($ᵗ Bool) := by
  classical
  erw [Issuance.startAt,map_eq_bind_pure_comp]
  refine bind_congr fun k => ?_
  change Bool at k
  have initial : (Issue.signer d i).initial k = pure () := rfl
  erw [initial,pure_bind]
  have pre : (p).before ((scheme d i).pk k) h = requestBit := rfl
  have ok (b : Bool) : (Issue.policy d i).allows ((scheme d i).pk k) (values b) = true := rfl
  erw [pre,requestBit,simulateQ_bind,StateT.run_bind,sendBit,simulateQ_spec_query,
    Machine.phase,StateT.run]
  dsimp only
  erw [ite_eq_left (ok false),pure_bind]
  cases free
  · erw [ite_eq_right (show (none : Option (Unit × Unit)).isSome ≠ true by decide),
      simulateQ_bind,StateT.run_bind,sendBit,simulateQ_spec_query,
      Machine.phase,StateT.run]
    dsimp only
    erw [ite_eq_left (ok true),pure_bind]
    rfl
  · erw [ite_eq_left (show (some ((),())).isSome = true from rfl),
      simulateQ_pure,StateT.run_pure,pure_bind]
    rfl

theorem runShape (z : Run d i p) (hz : z ∈ support (Issue.play d i p)) :
    z.2.1.2.1 = !free ∧ z.2.1.2.2 = [values (!free)] ∧ Issue.accepts d i p z := by
  erw [Issue.play,mem_support_bind_iff] at hz
  obtain ⟨h,_,tail⟩ := hz
  erw [mem_support_bind_iff] at tail
  obtain ⟨a,ha,rest⟩ := tail
  erw [prefixLaw,support_map] at ha
  obtain ⟨k,_,rfl⟩ := ha
  erw [mem_support_bind_iff] at rest
  obtain ⟨n,_,last⟩ := rest
  erw [support_pure,Set.mem_singleton_iff] at last
  subst z
  refine ⟨rfl,rfl,rfl,passes (rule free) h n k (!free) ?_⟩
  cases free
  · rfl
  · trivial

/-- The state is the reply-dependent bit. This reader receives only
the public prefix, without the issuer tape or the successful log. -/
def readBit : CoreReader d i p :=
  fun _ _ b _ => pure (some (values b,(),fun _ => ()))

theorem cap (pk : Bool) :
    IsQueryBoundP (forger d i p (readBit free) pk) (fun u => u.isRight = true) 2 :=
  Issue.calls d i p (readBit free) 2 (fun _ _ => atMostTwo) pk

theorem readShape (y : Sample d i p) (hy : y ∈ support (Issue.trial d i p (readBit free))) :
    y.2 = some (values (!free),(),fun _ => ()) ∧
    y.1.2.1.2.2 = [values (!free)] ∧ Issue.accepts d i p y.1 ∧ ¬ cdMiss d i p y := by
  simp only [Issue.trial,invoke,readBit,map_pure,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨state,log,accept⟩ := runShape free z hz
  refine ⟨congrArg (fun b => some (values b,(),fun _ => ())) state,log,accept,?_⟩
  intro h
  refine h.2 ⟨(values z.2.1.2.1,(),fun _ => ()),rfl,?_,?_,?_⟩
  · change rule free (Issue.key d i p z) z.2.1.2.1
    erw [state]
    cases free
    · rfl
    · trivial
  · intro _ ha
    exact False.elim (List.not_mem_nil ha)
  · intro j
    rfl

theorem zeroCoreLoss : cdLoss d i p (readBit free) = 0 := by
  exact (prEvent_eq_zero_iff _ _).mpr fun y hy => (readShape free y hy).2.2.2

theorem zeroClient : Issue.advantage d i p (readBit free) = 0 := by
  rw [advantage_eq]
  apply (prEvent_eq_zero_iff _ _).mpr
  intro y hy
  obtain ⟨reported,log,_,_⟩ := readShape free y hy
  rintro ⟨m,a,out,_,fresh⟩
  change y.2.map (signed d) = some (m,a) at out
  rw [reported] at out
  have E : values (!free) = m := (Prod.mk.inj (Option.some.inj out)).1
  exact fresh (show m ∈ y.1.2.1.2.2 by rw [log,← E]; exact List.mem_singleton_self _)

theorem oldResult : win old (issuer false) (wallet false) = 0 ∧
    recoveryLoss old (issuer false) (wallet false) (readBit false) = 0 := by
  obtain ⟨a,b⟩ := oldAttribution (issuer false) (wallet false) (readBit false)
  have noLoss : recoveryLoss old (issuer false) (wallet false) (readBit false) = 0 := by
    refine le_antisymm (b.trans ?_) zero_le
    exact (add_le_add (zeroCoreLoss false).le (zeroClient false).le).trans (zero_add _).le
  exact ⟨le_antisymm (a.trans noLoss.le) zero_le,noLoss⟩

def fullReader : PrefixView.Reader d i p :=
  fun _ a => pure (some (values a.2.1,(),fun _ => (),fun _ => ()))

theorem oldCertified : PrefixView.failure old (issuer false) (wallet false) (fullReader false) = 0 := by
  apply (prEvent_eq_zero_iff _ _).mpr
  intro y hy
  erw [PrefixView.audit,mem_support_bind_iff] at hy
  obtain ⟨z,hz,output⟩ := hy
  erw [fullReader,map_pure,support_pure,Set.mem_singleton_iff] at output
  subst y
  obtain ⟨state,log,_⟩ := runShape false z hz
  intro bad
  refine bad.2 ⟨(values z.2.1.2.1,(),fun _ => (),fun _ => ()),rfl,⟨?_,rfl⟩,?_,rfl,(),(),?_⟩
  · exact (valid required (item z.2.2) z.2.1.1 (witness z.2.1.2.1)).mpr ⟨state,state⟩
  · erw [log,state]
    exact List.mem_singleton_self _
  · exact (signsExactly false z.2.1.1 (values z.2.1.2.1)).mpr state

theorem newResult : win (desc true) (issuer true) (wallet true) = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  obtain ⟨_,log,accept⟩ := runShape true z hz
  refine ⟨accept,?_⟩
  rintro ⟨m,mem,_,a,aux,ok,_⟩
  erw [log,List.mem_singleton] at mem
  subst m
  have clear := ((valid either _ _ (values false,a,aux)).mp ok).2
  exact Bool.false_ne_true clear

theorem anyReader (e : PrefixView.Reader (desc true) (issuer true) (wallet true)) :
    PrefixView.failure (desc true) (issuer true) (wallet true) e = 1 :=
  le_antisymm (prEvent_le_one _)
    (newResult.symm.trans_le (PrefixView.noRecord _ _ _ e))

theorem issuanceSeparation :
    Exchange.Shared.Transfer.Covered old (changeTo either) ∧
    old.protocol.Complete ∧ (desc true).protocol.Complete ∧
    old.protocol.Private 0 ∧ (desc true).protocol.Private 0 ∧
    old.task.Knowledge (pure ()) unrestricted 0 ∧
    (desc true).task.Knowledge (pure ()) unrestricted 0 ∧
    Laws (coreSystem old.c (authentication either) (core either))
      (allPrograms Input TransferBit.Cred) 0 0 ∧
    win old (issuer false) (wallet false) = 0 ∧
    recoveryLoss old (issuer false) (wallet false) (readBit false) = 0 ∧
    PrefixView.failure old (issuer false) (wallet false) (fullReader false) = 0 ∧
    cdLoss (desc true) (issuer true) (wallet true) (readBit true) = 0 ∧
    Issue.advantage (desc true) (issuer true) (wallet true) (readBit true) = 0 ∧
    win (desc true) (issuer true) (wallet true) = 1 ∧
    ∀ e, PrefixView.failure (desc true) (issuer true) (wallet true) e = 1 :=
  ⟨covered either,complete required,complete either,oldPrivate,transferredPrivacy either,
    oldKnowledge,knowledge either (fun _ => trivial),coreLaws either,
    oldResult.1,oldResult.2,oldCertified,zeroCoreLoss true,zeroClient true,newResult,anyReader⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.TransferBit
