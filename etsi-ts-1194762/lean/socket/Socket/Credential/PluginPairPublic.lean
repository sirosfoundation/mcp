-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginPairAppend
import Socket.Credential.PluginPairRecovery

/-! # Public witness and signed-coordinate interpretation after insertion

The same enlarged experiment retains the actual public witness map,
including all openings at their signed coordinates. A distinct-position
condition is local to each selection. Different plugins can overlap.
The appended-coordinate route rechecks the widened core's layout and
preserves the old public predicates on the projected statements. -/

namespace Socket.Credential.Pair.Extension

open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out Packet : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S) (A : Frame.Addition F G Out Packet)
  (D : Extension A H Chal L Msg)

local notation "Y" => D.install X A
local notation "V" => D.setting (S := S) A

set_option maxHeartbeats 1000000

variable (R : X.frame.PublicRelation)
  (test : A.Stmt → List F → A.meaning.Wit → Prop)

def relation : (Y).frame.PublicRelation where
  verify := R.verify
  predicate := Fin.cases test R.predicate

theorem implements (k : I.Key) (prior : X.frame.Implements R k)
    (fresh : ∀ s ops w, A.meaning.iss s (ops.map Prod.fst) → A.meaning.rel s ops w →
      test s (ops.map Prod.fst) w) :
    (Y).frame.Implements (D.relation X A R test) k :=
  ⟨prior.1, Fin.cases fresh prior.2⟩

def Distinct : Prop :=
  ∀ o, (V).ok o = true →
    ((A.wire o).filterMap fun j => (X.frame.indices (A.original o))[j]?).Nodup

theorem layout (prior : ∀ u, S.ok u = true → X.frame.SetLayout u)
    (fresh : D.Distinct X A) (o : Packet) (ok : (V).ok o = true) :
    (Y).frame.SetLayout o := by
  obtain ⟨idx,disc,hidden,each⟩ := prior (A.original o) (Bool.and_eq_true_iff.mp ok).1
  exact ⟨idx,disc,hidden, Fin.cases (fresh o ok) each⟩

variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [Inhabited Msg] [DecidableEq Msg]
  {Nonce R₁ R₂ T : Type} [SampleableType Nonce] [Fintype Nonce]
  (J : FreshSigner I R₁ R₂ T)
  (B : UnfAdv H Chal R₂ R₁ Msg Nonce Packet I.Public L)
  (q₁ q₂ s : ℕ)

open Classical in
/-- The same price gives both a certificate with the actual siblings
and a public witness explaining them. Verification remains a check of
the original packet. No new oracle calls or fresh issuance are used. -/
theorem publicRecovery (prior : X.Sound) (next : D.Ready X A)
    (oldPublic : ∀ k, X.frame.Implements R k)
    (newPublic : ∀ s ops w, A.meaning.iss s (ops.map Prod.fst) → A.meaning.rel s ops w →
      test s (ops.map Prod.fst) w)
    (shape : ∀ u, S.ok u = true → X.frame.SetLayout u) (distinct : D.Distinct X A)
    (b : ∀ i, Stmt i → Nonce → Prop) (fresh : A.Stmt → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (u : ℕ) (hν : NonceBound b ν)
    (extra : ∀ s, (Finset.univ.filter fun n => fresh s n).card ≤ u)
    {h ℓ : ℕ} (hm : HashMult (V) h)
    (bound : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ) (hb : D.slot.Bound)
    (hs : ∀ pk, IsQueryBoundP (B.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (B.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (B.phase2 st n) (· matches .inr _) q₂) :
    let cost := D.price X A J B q₁ q₂ ν u h ℓ
    let binds := bindAll A b fresh
    ((fun z => z.1.1) <$> (Y).onlineRetained J B q₂ =ᵈ (Y).onlineOriginal J B) ∧
    Pr{let z ← (Y).onlineRetained J B q₂}[(Y).Accepted binds z.1.1 ∧ ¬ ((Y).Certified binds z.1 ∧
        (Y).PublicExplanation (D.relation X A R test) z.1)]
      ≤ cost ∧
    Pr{let z ← (Y).onlineOriginal J B}[(Y).Win binds z] ≤ cost ∧
    expRuns ((Y).onlineRetained J B q₂) ≤ 1 + (h * (q₂ + (P + 2)) : ℝ≥0∞) ∧
    ∀ pk, IsQueryBoundP ((Y).forger B q₂ pk) (fun q => q.isRight = true) s ∧
      IsQueryBoundP ((Y).reporter B q₂ pk) (fun q => q.isRight = true) s := by
  obtain ⟨law,fail,win,cost,calls⟩ := D.incremental X A J B q₁ q₂ s prior next b fresh
    ν u hν extra hm bound hb hs hq₁ hq₂
  refine ⟨law,?_,win,cost,calls⟩
  refine le_trans (prEvent_mono _ _ _ ?_) fail
  intro z miss
  refine ⟨miss.1,fun ok => miss.2 ⟨ok,?_⟩⟩
  exact (Y).certified_explains (D.relation X A R test) (D.sound X A prior next)
    (fun key => D.implements X A R test key (oldPublic key) newPublic)
    (D.layout X A shape distinct) (bindAll A b fresh) ok

end Socket.Credential.Pair.Extension

namespace Socket.Credential.Pair.Append
open Star

variable {F G Msg H Chal Out Packet Full : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit Stmt' Proof' Commit' : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S)
  {T : StarSetting (P+1) Stmt' Proof' Commit' H Chal Packet}
  (R : Append X T)

local notation "Y" => R.rebuild X

def relation (d : X.frame.PublicRelation) : (Y).frame.PublicRelation :=
  ⟨d.verify,d.predicate⟩

theorem implements (d : X.frame.PublicRelation) (k : I.Key) (h : X.frame.Implements d k) :
    (Y).frame.Implements (R.relation X d) k := h

theorem limits [Fintype Chal] {ℓ : ℕ}
    (prior : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (core : R.slot.Bound) :
    ∀ i, ((Y).slots i).Bound ∧ ((Y).slots i).ell ≤ max ℓ R.slot.ell :=
  Fin.cases ⟨core,le_max_right _ _⟩ (fun p =>
    ⟨(prior p.succ).1,(prior p.succ).2.trans (le_max_left _ _)⟩)

variable [Field F] [AddCommGroup G] [Module F G]

/-- Every old selection keeps its order. The new signed coordinate
must be fresh even when an old committed position is unused. -/
theorem layout (prior : R.Local X) (core : R.Core X)
    (shape : ∀ o, T.ok o = true → X.frame.SetLayout (R.project o))
    (o : Packet) (ok : T.ok o = true) : (Y).frame.SetLayout o := by
  obtain ⟨ids,disc,disjoint,each⟩ := shape o ok
  refine ⟨List.nodup_append.mpr ⟨ids,List.nodup_singleton _,?_⟩,disc,?_,?_⟩
  · intro j hj l hl eq
    exact core.unused o ok ((eq.trans (List.mem_singleton.mp hl)) ▸ hj)
  · intro j hj mem
    rcases List.mem_append.mp mem with old | new
    · exact disjoint hj old
    · exact core.hidden o ok ((List.mem_singleton.mp new) ▸ hj)
  · intro p
    have same : (Y).frame.selectedCoordinates o p =
        X.frame.selectedCoordinates (R.project o) p := by
      apply List.filterMap_congr
      intro i hi
      have bound : i < (X.frame.indices (R.project o)).length := by
        rw [core.length o ok]
        exact (prior.wired _ ok p).1 i hi
      exact List.getElem?_append_left bound
    rw [same]
    exact each p

theorem distinct (A : Frame.Addition F G Packet Full) (D : Extension A H Chal L Msg)
    (extra : R.Additional X A D) : D.Distinct (Y) A := by
  intro o ok
  rw [extra.wire o ok]
  simp only [List.filterMap_cons,List.filterMap_nil]
  split <;> simp

end Socket.Credential.Pair.Append
