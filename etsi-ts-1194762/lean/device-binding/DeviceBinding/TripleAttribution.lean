-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmRecovery
import DeviceBinding.PSDatePmRecovery

/-! # One retained record for DATE and the ordered polynomial

A signed index can occur in both projections. Each returns its actual
reader result with the same signed value and the same blinding at that
index. Both refer to the original packet. The rule does not require the
credentials to have a common proof, signing algorithm or issuer key. -/

namespace DeviceBinding.TripleAttribution
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L k : ℕ} {Msg H Out Nonce : Type} {I : Scheme BLSScalar L}
  {Stmt Proof Commit : Fin 3 → Type}
  {S : StarSetting 3 Stmt Proof Commit H FieldWord Out}
  (X : Pair I BlsG1 Msg S) (R : X.frame.PublicRelation)

structure Slot where
  index : Fin L
  point : Out → BlsG1
  order : Fin k → Fin L
  scalar : BLSScalar
  basis : BlsG1
  nym : Out → BlsG1
  coefficients : ∀ o, X.frame.selectedCoordinates o 1 = List.ofFn order
  evaluates : ∀ o (a : Fin k → BLSScalar) w,
    R.predicate 1 (X.frame.statement 1 o) (List.ofFn a) w →
      Pseudonym.polynomialValue scalar a • basis = nym o
  packed : (X.frame.meaning 0).Wit → ℕ
  lo : ℕ
  hi : ℕ
  selected : ∀ o, X.frame.selectedCoordinates o 0 = [index]
  wired : ∀ o, (X.frame.meaning 0).commits (X.frame.statement 0 o) = [point o]
  range : ∀ o m w, R.predicate 0 (X.frame.statement 0 o) [m] w →
    m.val = packed w ∧ lo ≤ m.val ∧ m.val ≤ hi

namespace Slot
variable {X R} (slot : Slot (k := k) X R)
local notation "Trace" => (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin 3 → FieldWord)) ×
    ExtOut Out Proof

def IssuedBoth (z : Trace) : Prop :=
  let o := z.1.2.2.2.1
  let log := z.1.2.1
  ∃ (π : ∀ i, Proof i) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
    let m := X.frame.enc (M slot.index)
    z.2 = some (o,π) ∧ X.witnessReading z.2 = some u ∧
    X.frame.ExactReturns o (X.core o (π 0)) (X.read o π) u ∧ X.frame.PublicHolds R o u ∧
    X.frame.scan log u.core.values = some M ∧ M ∈ log ∧ X.frame.admits M ∧
    u.core.values = X.frame.enc ∘ M ∧ (∀ a ∈ X.frame.disclosed o, M a.1 = a.2) ∧
    X.read o π 0 = .inl ([(m,u.blind slot.index)],u.aux 0) ∧
    Opens X.frame.pg (slot.point o) (m,u.blind slot.index) ∧
    m.val = slot.packed (u.aux 0) ∧ slot.lo ≤ m.val ∧ m.val ≤ slot.hi ∧
    X.read o π 1 = .inl (List.ofFn (fun j => (X.frame.enc (M (slot.order j)),u.blind (slot.order j))),u.aux 1) ∧
    Pseudonym.polynomialValue slot.scalar (fun j => X.frame.enc (M (slot.order j))) •
      slot.basis = slot.nym o ∧
    ∀ j, slot.order j = slot.index →
      (X.frame.enc (M (slot.order j)),u.blind (slot.order j)) = (m,u.blind slot.index)

theorem issued {z : Trace} (h : X.PublicExplanation R z) :
    slot.IssuedBoth z := by
  obtain ⟨π,u,M,saved,read,actual,holds,scan,mem,adm,encoded,raw⟩ := h
  refine ⟨π,u,M,saved,read,actual,holds,scan,mem,adm,encoded,raw,?_⟩
  have result := actual.2.2 0
  obtain ⟨_,_,op,pred⟩ := holds.2.2.2.2.2 0
  rw [slot.selected,List.map_singleton,encoded] at result op pred
  rw [slot.wired] at op
  obtain ⟨rawDay,lo,hi⟩ := slot.range _ _ _ pred
  have pmRead := actual.2.2 1
  have pmPred := (holds.2.2.2.2.2 1).2.2.2
  rw [slot.coefficients,List.map_ofFn,encoded] at pmRead pmPred
  refine ⟨result,(List.forall₂_cons.mp op).1,rawDay,lo,hi,pmRead,slot.evaluates _ _ _ pmPred,?_⟩
  intro j eq
  rw [eq]

variable [DecidableEq H] [SampleableType Nonce] [Fintype Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  {R₁ R₂ T : Type} (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H FieldWord R₂ R₁ Msg Nonce Out I.Public L)
  (q₁ q₂ s : ℕ) (binds : ∀ i, Stmt i → Nonce → Prop)

def Guarantee : Prop :=
    ((fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) ∧
    Pr{let z ← X.onlineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ slot.IssuedBoth z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + X.onlineScans J A q₂ ∧
    expRuns (X.onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 4

theorem recover (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (hν : NonceBound binds (fun _ => 1))
    (hd : HashMult S 1) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ BbsDate.ell)
    (sound : X.Sound)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    slot.Guarantee J A q₁ q₂ binds := by
  obtain ⟨original,fail,cost⟩ := X.onlineJointPublic J A q₂ s hs R impl shape binds
    (fun _ => 1) hν hd hκ sound q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨original,?_,cost.trans (le_of_eq (by push_cast; ring))⟩
  refine (prEvent_mono _ _ _ (fun z hz => ⟨hz.1,fun v => hz.2 (slot.issued v)⟩)).trans
    (fail.trans (le_of_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_comm (q₁ : ℝ≥0∞)]

end Slot

variable {N D : ℕ} {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (encode : Nonce → Octets)
    [SampleableType Nonce] [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]

section Ps

variable (p : PSDatePm.Config L N D k Msg)

noncomputable def psSlot : Slot (k := k) (p.pair e) (p.relation e) where
  index := p.pos p.date.position
  point o := o.1.commitments p.date.position
  order := p.pos ∘ p.pm.positions
  scalar := p.pm.scopeScalar
  basis := p.pm.scopePoint
  nym o := o.1.nym
  coefficients _ := p.projected
  evaluates _ a w h := by
    change p.nymCondition _ (List.ofFn a) w at h
    rw [List.ofFn_injective h.1]
    exact h.2
  packed w := w.1
  lo := p.date.lo
  hi := p.date.hi
  selected o := by
    change [p.date.position.val].filterMap (fun b => (List.ofFn p.pos)[b]?) = _
    simp [List.getElem?_ofFn,p.date.position.isLt]
  wired _ := rfl
  range _ m w h := by
    change [m.val] = [w.1] ∧ p.date.lo ≤ w.1 ∧ w.1 ≤ p.date.hi at h
    have eq := List.singleton_inj.mp h.1
    exact ⟨eq,by rw [eq]; exact h.2⟩

theorem ps_recovery [DecidableEq (PSDatePm.Address GT L N D)]
    (base : {b : BlsG1 // b ≠ 0})
    (A : UnfAdv (PSDatePm.Address GT L N D) FieldWord BlsG1 BlsG1 Msg Nonce
      (PSDatePm.Family.Decorated 2 (PSDatePm.Packet L N D k Msg)) (PS.Public BlsG2 L) L)
    (q₁ q₂ s : ℕ) (inj : Function.Injective encode)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (psSlot e p).Guarantee (p.toConfig.signer e base) A q₁ q₂ (p.binds encode) :=
  (psSlot e p).recover _ A q₁ q₂ s _ (p.implements e) (p.shape e)
    (p.oneNonce encode inj) (p.mult e)
    (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩) (p.sound e) hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))

end Ps

section Bbs
open BbsDatePm
variable [DecidableEq GT] (b : BbsDatePm.Config L N k Msg)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey b.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, e a b.setup.bp2 = 0 → a = 0)

local notation "V" => b.ports e
local notation "X" => BbsDatePm.socket V b.check b.pg (b.bbs e sample key sign nd) (b.plugins e)
local notation "Disc" => (fun z : Decorated (Packet L N k Msg) => BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X b.encode b.admits Disc

noncomputable def bbsSlot : Slot (k := k) Y (b.relation e sample key sign nd) where
  index := b.indexes b.date.position
  point o := o.1.statement.fields.commitments b.date.position
  order := b.indexes ∘ b.pm.positions
  scalar := b.pm.scopeScalar
  basis := b.pm.scopePoint
  nym o := o.1.nym
  coefficients _ := DatePm.lookup b.indexes b.pm.positions
  evaluates o a w h := by
    change List.ofFn a = List.ofFn (fun j => (w j).1) ∧
      Pseudonym.polynomialValue b.pm.scopeScalar (fun j => (w j).1) •
        b.pm.scopePoint = o.1.nym at h
    rw [List.ofFn_injective h.1]
    exact h.2
  packed w := w.1
  lo := b.date.lo
  hi := b.date.hi
  selected o := by
    change [b.date.position.val].filterMap (fun i => (List.ofFn b.indexes)[i]?) = _
    simp [List.getElem?_ofFn,b.date.position.isLt]
  wired _ := rfl
  range _ m w h := by
    change [m.val] = [w.1] ∧ b.date.lo ≤ w.1 ∧ w.1 ≤ b.date.hi at h
    have eq := List.singleton_inj.mp h.1
    exact ⟨eq,by rw [eq]; exact h.2⟩

theorem bbs_recovery (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 Msg Nonce
      (Decorated (Packet L N k Msg)) (ConfiguredBbsPublicKey b.setup) L)
    (q₁ q₂ s : ℕ) (inj : Function.Injective encode)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (bbsSlot e b sample key sign nd).Guarantee (BbsDraw.signer X) A q₁ q₂ (b.binds e encode) :=
  (bbsSlot e b sample key sign nd).recover _ A q₁ q₂ s _ (b.implements e sample key sign nd)
    (b.shape e sample key sign nd) (b.oneNonce e encode inj) (BbsDatePm.mult V b.check)
    (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩) (b.sound e sample key sign nd) hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))

end Bbs

end DeviceBinding.TripleAttribution
