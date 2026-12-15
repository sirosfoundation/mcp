-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginPairPublic

/-! # Quantitative endpoint when the plugin needs another commitment

The new slot is disjoint both in the commitment list and in the
address space in this specialization. The issuer enforces both extra
restrictions. The signed vector length is unchanged. All costs use the
new adversary, updated core and actual new query bounds. -/

namespace Socket.Credential.Pair.Append
open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out Packet Full : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit Stmt' Proof' Commit' : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S)
  {T : StarSetting (P+1) Stmt' Proof' Commit' H Chal Packet}
  (R : Append X T) (A : Frame.Addition F G Packet Full) (D : Extension A H Chal L Msg)

local notation "Base" => R.rebuild X
local notation "New" => D.install (Base) A

theorem admission (M : Fin L → Msg) :
    (New).frame.admits M ↔ (X.frame.admits M ∧ R.restrict M) ∧ D.restrict M := Iff.rfl

variable [Field F] [AddCommGroup G] [Module F G]

/-- Every checked presentation uses precisely the newly selected
signed coordinate on the new wire. -/
theorem selected (core : R.Core X) (extra : R.Additional X A D)
    (o : Full) (ok : (D.setting (S := T) A).ok o = true) :
    (New).frame.selectedCoordinates o 0 = [R.index (A.original o)] := by
  change ((A.wire o).filterMap fun j =>
    ((Base).frame.indices (A.original o))[j]?) = _
  rw [extra.wire _ ok, ← core.length _ (Bool.and_eq_true_iff.mp ok).1]
  simp [rebuild]

variable [DecidableEq F] [DecidableEq G] [DecidableEq Msg] [Inhabited Msg]
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  {Nonce R₁ R₂ Ticket : Type} [SampleableType Nonce] [Fintype Nonce]
  (J : FreshSigner I R₁ R₂ Ticket)
  (B : UnfAdv H Chal R₂ R₁ Msg Nonce Full I.Public L)
  (q₁ q₂ s : ℕ)

set_option maxHeartbeats 1000000

open Classical in
/-- `d` prices the widened setting, before adding the new proof.
Only the old plugins' compatibility bounds are reused. The new core
and new slot each contribute their own incompatible-answer bound. -/
theorem disjointRecovery (prior : R.Local X) (core : R.Core X)
    (transport : R.Transport X) (added : R.Additional X A D)
    (pub : X.frame.PublicRelation) (test : A.Stmt → List F → A.meaning.Wit → Prop)
    (oldPublic : ∀ k, X.frame.Implements pub k)
    (newPublic : ∀ s ops w, A.meaning.iss s (ops.map Prod.fst) → A.meaning.rel s ops w →
      test s (ops.map Prod.fst) w)
    (shape : ∀ o, T.ok o = true → X.frame.SetLayout (R.project o))
    (b : ∀ i, Stmt' i → Nonce → Prop) (fresh : A.Stmt → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (u : ℕ) (hν : NonceBound b ν)
    (extra : ∀ s, (Finset.univ.filter fun n => fresh s n).card ≤ u)
    {d ℓ : ℕ} (hm : HashMult T d)
    (sep : ∀ o i v, D.address (A.statement o) (D.fs.firstMsg (A.statement o) (D.proof o)) ≠
      T.hashOf i v)
    (bound : ∀ p : Fin P, (X.slots p.succ).Bound ∧ (X.slots p.succ).ell ≤ ℓ)
    (hc : R.slot.Bound) (hb : D.slot.Bound)
    (hs : ∀ pk, IsQueryBoundP (B.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (B.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (B.phase2 st n) (· matches .inr _) q₂) :
    let loss := D.price (Base) A J B q₁ q₂ ν u (max d 1) (max ℓ R.slot.ell)
    let binds := Extension.bindAll A b fresh
    let final := D.relation (Base) A (R.relation X pub) test
    ((fun z => z.1.1) <$> (New).onlineRetained J B q₂ =ᵈ (New).onlineOriginal J B) ∧
    Pr{let z ← (New).onlineRetained J B q₂}[(New).Accepted binds z.1.1 ∧
      ¬ ((New).Certified binds z.1 ∧ (New).PublicExplanation final z.1)] ≤ loss ∧
    Pr{let z ← (New).onlineOriginal J B}[(New).Win binds z] ≤ loss ∧
    expRuns ((New).onlineRetained J B q₂) ≤ 1 + ((max d 1 : ℕ) * (q₂ + (P + 2)) : ℝ≥0∞) ∧
    ∀ pk, IsQueryBoundP ((New).forger B q₂ pk) (fun q => q.isRight = true) s ∧
      IsQueryBoundP ((New).reporter B q₂ pk) (fun q => q.isRight = true) s := by
  obtain ⟨priorSound,next,_⟩ := R.revalidated X A D prior core transport added
  have limits : ∀ i, ((Base).slots i).Bound ∧ ((Base).slots i).ell ≤ max ℓ R.slot.ell :=
    Fin.cases ⟨hc,le_max_right _ _⟩ (fun p =>
      ⟨(bound p).1,(bound p).2.trans (le_max_left _ _)⟩)
  exact D.publicRecovery (Base) A (R.relation X pub) test J B q₁ q₂ s priorSound next
    (fun k => R.implements X pub k (oldPublic k)) newPublic (R.layout X prior core shape)
    (R.distinct X A D added) b fresh ν u hν extra (D.disjoint A hm sep)
    limits hb hs hq₁ hq₂

end Socket.Credential.Pair.Append
