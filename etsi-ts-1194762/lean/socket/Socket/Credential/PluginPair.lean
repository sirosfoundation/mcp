-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginExtension
import Socket.Credential.Pair
import Socket.Credential.Retained

/-! # Incremental installation of one pair plugin

Slot 0 remains the credential. Slot 1 is the new plugin, followed by
the existing plugins. All use one logical challenge oracle. The old
packet projection must be valid at its actual context. The new gate
can impose additional public checks and the issuer can restrict the
admitted records. This is a constructor for an enlarged verifier. -/

namespace Socket.Credential.Pair

open Star ENNReal

variable {F G Msg H Chal Out Packet : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S) (A : Frame.Addition F G Out Packet)

structure Extension (A : Frame.Addition F G Out Packet) (H Chal : Type) (L : ℕ)
    (Msg : Type) where
  Body : Type
  First : Type
  fs : CompactFS A.Stmt Body First Chal
  proof : Packet → Body
  address : A.Stmt → First → H
  injective : ∀ s c s' c', address s c = address s' c' → s = s' ∧ c = c'
  gate : Packet → Bool
  restrict : (Fin L → Msg) → Prop
  slot : PairSlot Chal
  read : Packet → Body → A.meaning.Result

namespace Extension

variable (D : Extension A H Chal L Msg)

/-- Insert after the core in a homogeneous family. -/
def add {V : Type*} (a : Fin (P+1) → V) (b : V) : Fin (P+2) → V :=
  Fin.cases (a 0) (Fin.cases b (fun i => a i.succ))

def old : Fin (P+1) → Fin (P+2) := Fin.cases 0 (fun i => i.succ.succ)

def setting : StarSetting (P+2) (add Stmt A.Stmt) (add Proof D.Body)
    (add Commit D.First) H Chal Packet where
  fs := Fin.cases (S.fs 0) (Fin.cases D.fs (fun p => S.fs p.succ))
  stmt := Fin.cases (S.stmt 0 ∘ A.original)
    (Fin.cases A.statement (fun p => S.stmt p.succ ∘ A.original))
  proof := Fin.cases (S.proof 0 ∘ A.original)
    (Fin.cases D.proof (fun p => S.proof p.succ ∘ A.original))
  hashIn := Fin.cases (S.hashIn 0) (Fin.cases D.address (fun p => S.hashIn p.succ))
  hashIn_inj := Fin.cases (S.hashIn_inj 0) (Fin.cases D.injective (fun p => S.hashIn_inj p.succ))
  ok o := S.ok (A.original o) && D.gate o

def install : Pair I G Msg (D.setting (S := S) A) where
  frame := { A.extend X.frame with admits := fun M => X.frame.admits M ∧ D.restrict M }
  slots := Fin.cases (X.slots 0) (Fin.cases D.slot (fun p => X.slots p.succ))
  core o := X.core (A.original o)
  plugin := Fin.cases D.read (fun p o => X.plugin p (A.original o))

local notation "Y" => D.install X A
local notation "V" => D.setting (S := S) A

/-- All old verifier addresses and statement/proof projections remain
unchanged on the original. This also covers repeated old addresses. -/
theorem hash_old (i : Fin (P+1)) (o : Packet) :
    (V).hashOf (old i) o = S.hashOf i (A.original o) := by
  cases i using Fin.cases <;> rfl

theorem hash_new (o : Packet) :
    (V).hashOf 1 o = D.address (A.statement o) (D.fs.firstMsg (A.statement o) (D.proof o)) := rfl

def bindAll {Nonce : Type} (b : ∀ i, Stmt i → Nonce → Prop) (fresh : A.Stmt → Nonce → Prop) :
    ∀ i, add Stmt A.Stmt i → Nonce → Prop :=
  Fin.cases (b 0) (Fin.cases fresh (fun i => b i.succ))

/-- The extra slot does not replace any of the old checks. It is
verified under its own answer and the very same verifier nonce. -/
theorem accepts [DecidableEq Chal] {Nonce : Type} (b : ∀ i, Stmt i → Nonce → Prop)
    (fresh : A.Stmt → Nonce → Prop) (k : I.Key) (log : List (Fin L → Msg)) (n : Nonce)
    (o : Packet) (answers : Fin (P+2) → Chal) :
    (Y).Accepted (bindAll A b fresh) (k,log,n,o,answers) ↔
      X.Accepted b (k,log,n,A.original o,answers ∘ old) ∧ D.gate o = true ∧
      D.fs.accepts (A.statement o) (D.proof o) (answers 1) = true ∧ fresh (A.statement o) n := by
  simp only [Accepted, StarSetting.accepts, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const]
  constructor
  · rintro ⟨⟨hh,ok⟩,key,nonce⟩
    obtain ⟨g,t⟩ := Bool.and_eq_true_iff.mp hh
    refine ⟨⟨⟨g,?_⟩,key,?_⟩,t,ok 1,nonce 1⟩
    · exact Fin.cases (ok 0) (fun p => ok p.succ.succ)
    · exact Fin.cases (nonce 0) (fun p => nonce p.succ.succ)
  · rintro ⟨⟨⟨g,ok⟩,key,nonce⟩,t,yes,hn⟩
    refine ⟨⟨Bool.and_eq_true_iff.mpr ⟨g,t⟩,?_⟩,key,?_⟩
    · exact Fin.cases (ok 0) (Fin.cases yes (fun p => ok p.succ))
    · exact Fin.cases (nonce 0) (Fin.cases hn (fun p => nonce p.succ))

/-- The enlarged extractor calls the same public readers on old siblings. -/
theorem readers (o : Packet) (π : ∀ i, add Proof D.Body i) :
    (Y).core o (π 0) = X.core (A.original o) (π 0) ∧
    (Y).read o π 0 = D.read o (π 1) ∧
    ∀ p : Fin P, (Y).read o π p.succ = X.plugin p (A.original o) (π p.succ.succ) :=
  ⟨rfl,rfl,fun _ => rfl⟩

theorem limits [Fintype Chal] {ℓ : ℕ}
    (prior : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (fresh : D.slot.Bound) :
    ∀ i, ((Y).slots i).Bound ∧ ((Y).slots i).ell ≤ max ℓ D.slot.ell := by
  have h (i) := And.intro (prior i).1 ((prior i).2.trans (le_max_left ℓ D.slot.ell))
  exact Fin.cases (h 0) (Fin.cases ⟨fresh,le_max_right _ _⟩ (fun p => h p.succ))

open Classical in
theorem nonces {Nonce : Type} [Fintype Nonce] (b : ∀ i, Stmt i → Nonce → Prop)
    (fresh : A.Stmt → Nonce → Prop) (ν : Fin (P+1) → ℕ) (u : ℕ)
    (prior : NonceBound b ν) (extra : ∀ s, (Finset.univ.filter fun n => fresh s n).card ≤ u) :
    NonceBound (bindAll A b fresh) (add ν u) :=
  Fin.cases (prior 0) (Fin.cases extra (fun p => prior p.succ))

theorem charges (ν : Fin (P+1) → ℕ) (u : ℕ) :
    (∑ i, ((add ν u i : ℕ) : ℝ≥0∞)) = (∑ i, (ν i : ℝ≥0∞)) + u := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := P) (fun i => (ν i : ℝ≥0∞))]
  change (ν 0 : ℝ≥0∞) + (u + ∑ p : Fin P, (ν p.succ : ℝ≥0∞)) = _
  rw [add_comm (u : ℝ≥0∞),← add_assoc]

/-- Hash multiplicity is over *all* outputs, not just one presentation. -/
theorem addresses (h : H) :
    {i | ∃ o, (V).hashOf i o = h} ⊆
      insert 1 (old '' {i | ∃ o, S.hashOf i o = h}) := by
  rintro i ⟨o,eq⟩
  cases i using Fin.cases with
  | zero => exact Or.inr ⟨0,⟨A.original o,eq⟩,rfl⟩
  | succ p =>
    cases p using Fin.cases with
    | zero => exact Or.inl rfl
    | succ p => exact Or.inr ⟨p.succ,⟨A.original o,eq⟩,rfl⟩

theorem multiplicity {d : ℕ} (prior : HashMult S d) : HashMult (V) (d+1) := by
  intro h
  refine (Set.ncard_le_ncard (D.addresses A h)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_image_le).trans (prior h)) 1)

/-- A tag avoiding *every* old address requires no multiplicity increase
when the original bound is already positive. -/
theorem disjoint {d : ℕ} (prior : HashMult S d) (sep : ∀ o i u,
    D.address (A.statement o) (D.fs.firstMsg (A.statement o) (D.proof o)) ≠ S.hashOf i u) :
    HashMult (V) (max d 1) := by
  intro h
  by_cases extra : ∃ o, (V).hashOf 1 o = h
  · obtain ⟨o,eq⟩ := extra
    refine le_trans (Set.ncard_le_ncard (t := ({1} : Set (Fin (P+2)))) ?_) ?_
    · intro i hi
      rcases D.addresses A h hi with h1 | ⟨j,⟨u,hj⟩,_⟩
      · exact h1
      · exact False.elim (sep o j u (eq.trans hj.symm))
    · rw [Set.ncard_singleton]; exact le_max_right _ _
  · refine le_trans (Set.ncard_le_ncard (t := old '' {i | ∃ o, S.hashOf i o = h}) ?_)
      ((Set.ncard_image_le).trans ((prior h).trans (le_max_left _ _)))
    intro i hi
    rcases D.addresses A h hi with h1 | hm
    · exact False.elim (extra (h1 ▸ hi))
    · exact hm

variable [Field F] [AddCommGroup G] [Module F G]

/-- Obligations for the new slot alone. The extra issuance restriction
is checked on the actual encoded messages at the ordered wires. -/
structure Ready : Prop where
  wired : ∀ o, (V).ok o = true → A.Wiring X.frame o
  holds : ∀ o π, (V).ok o = true →
    CompatPair D.fs D.slot (A.statement o) (D.proof o) π →
      A.meaning.Holds X.frame.pg (A.statement o) (D.read o π)
  admitted : ∀ M, X.frame.admits M → D.restrict M → ∀ o, (V).ok o = true → A.Guard X.frame o M

theorem sound (prior : X.Sound) (next : D.Ready X A) : (Y).Sound := by
  have project (o : Packet) (ok : (V).ok o = true) : S.ok (A.original o) = true :=
    (Bool.and_eq_true_iff.mp ok).1
  refine ⟨fun o h => prior.domain _ (project o h),?_,?_,?_,?_⟩
  · exact fun o h => (A.wired X.frame o).mpr ⟨prior.wired _ (project o h),next.wired o h⟩
  · exact fun k o π h => prior.core k _ π (project o h)
  · intro p
    cases p using Fin.cases with
    | zero => exact next.holds
    | succ p => exact fun o π h => prior.plugins p _ π (project o h)
  · rintro M ⟨adm,extra⟩ o h
    exact (A.linked X.frame o M).mpr ⟨prior.issuance M adm _ (project o h),
      next.admitted M adm extra o h⟩

end Extension
end Socket.Credential.Pair
