-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginPair
import Socket.Credential.OnlineCertified
import Socket.Credential.OnlineUnforge

/-! # One more plugin in the actual fresh-issuer experiment

The public client starts with an issuance interaction and hash queries.
The challenge nonce arrives only after signing closes. All query bounds
and reductions below refer to the enlarged client. In particular the
binding reduction runs the enlarged search with the enlarged verifier.
No old adversary's numerical advantage is inherited. -/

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

def previous (π : ∀ i, add Proof D.Body i) : ∀ i, Proof i :=
  Fin.cases (π 0) (fun p => π p.succ.succ)

variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]

/-- Every pair in the enlarged binding scanner comes from a real wired
occurrence in the previous scanner, or from the single new return.
An overlapping position may be tested twice. -/
theorem scan_split (o : Packet) (π : ∀ i, add Proof D.Body i)
    (v : Vector F L I.Auth) (a c : F × F) :
    (a,c) ∈ (Y).recordedPairs o v ((Y).read o π) ↔
      (a,c) ∈ X.recordedPairs (A.original o) v (X.read (A.original o) (D.previous A π)) ∨
      (A.single X.frame).Conflict o v (fun _ => D.read o (π 1)) a c := by
  rw [(Y).mem_recordedPairs,X.mem_recordedPairs]
  constructor
  · rintro ⟨p,h⟩
    cases p using Fin.cases with
    | zero => exact Or.inr ⟨0,h⟩
    | succ p => exact Or.inl ⟨p,h⟩
  · rintro (⟨p,h⟩ | ⟨_,h⟩)
    · exact ⟨p.succ,h⟩
    · exact ⟨0,h⟩

/-- At most one extra candidate per occurrence in the added wire. -/
theorem scan_count (o : Packet) (π : ∀ i, add Proof D.Body i)
    (v : Vector F L I.Auth) :
    ((Y).recordedPairs o v ((Y).read o π)).length ≤
      (A.wire o).length +
        ((List.finRange P).map (fun p => (X.frame.wire p (A.original o)).length)).sum := by
  refine ((Y).recordedPairs_length _ _ _).trans ?_
  rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons]
  exact le_rfl

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [Inhabited Msg] [DecidableEq Msg]
  {Nonce R₁ R₂ T : Type} [SampleableType Nonce] [Fintype Nonce]
  (J : FreshSigner I R₁ R₂ T)
  (B : UnfAdv H Chal R₂ R₁ Msg Nonce Packet I.Public L)
  (q₁ q₂ s : ℕ)

local notation "N" => Fintype.card Nonce
local notation "C" => Fintype.card Chal

/-- Add one nonce charge, one verifier query in the replay budget
and the larger incompatible-answer bound. For multiplicity h use
`multiplicity` unconditionally or `disjoint` when the tags separate.
The loss also includes the actual two issuer clients, binding and
encoding scanners, and all old plus new plugin failure reporters. -/
noncomputable def price (ν : Fin (P+1) → ℕ) (u h ℓ : ℕ) : ℝ≥0∞ :=
  (q₁ * ((∑ i, (ν i : ℝ≥0∞)) + u) : ℝ≥0∞) / N +
    (h * (q₂ + (P + 2)) * (max ℓ D.slot.ell : ℕ) : ℝ≥0∞) / C +
      (Y).onlineScans J B q₂

open Classical in
/-- One game and one price for both actual recovery failure and
plain acceptance without a supporting record. The original law includes
the key sample, the successful raw log in order, nonce, packet and
every verifier answer. Count each issuer reduction separately. -/
theorem incremental (prior : X.Sound) (next : D.Ready X A)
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
    Pr{let z ← (Y).onlineRetained J B q₂}[(Y).Accepted binds z.1.1 ∧ ¬ (Y).Certified binds z.1]
      ≤ cost ∧
    Pr{let z ← (Y).onlineOriginal J B}[(Y).Win binds z] ≤ cost ∧
    expRuns ((Y).onlineRetained J B q₂) ≤ 1 + (h * (q₂ + (P + 2)) : ℝ≥0∞) ∧
    ∀ pk, IsQueryBoundP ((Y).forger B q₂ pk) (fun q => q.isRight = true) s ∧
      IsQueryBoundP ((Y).reporter B q₂ pk) (fun q => q.isRight = true) s := by
  have full := D.sound X A prior next
  have hn := nonces A b fresh ν u hν extra
  have hl := D.limits X A bound hb
  obtain ⟨law,recovers,runs⟩ := (Y).onlineCertified J B q₂ s hs (bindAll A b fresh) (add ν u)
    hn hm hl full q₁ hq₁ hq₂
  have win := (Y).onlineUnforge J B q₂ s hs (bindAll A b fresh) (add ν u)
    hn hm hl full q₁ hq₁ hq₂
  have count : ((P + 1 : ℕ) : ℝ≥0∞) + 1 = (P : ℝ≥0∞) + 2 := by
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  rw [Nat.cast_sum, charges,count] at recovers win
  rw [count] at runs
  exact ⟨law,recovers,win,runs,(Y).issuer_calls B q₂ s hs⟩

end Socket.Credential.Pair.Extension
