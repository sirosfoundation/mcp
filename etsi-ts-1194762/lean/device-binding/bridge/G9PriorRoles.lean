-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PriorDecomposition
import G9JointRetabling

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open DeviceBinding.PublicRounds Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork AnonymousEnrollment
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 320000
set_option maxRecDepth 8200

/-! A pre-nonce address can specify at most one candidate digest for a
given replay role. No disjointness between roles is required. -/

variable {A : Type}

def targetAt (a : ByteArray) (d : BindingDigest) : Fin 4 → Prop :=
  Fin.snoc (fun j => a = blockKey d.val 1 (mixedScalarDST j))
    (∃ t, Alias.Registered t ∧ a = bindingAddress d t)

theorem target_unique (i : Fin 4) (a : ByteArray) (d e : BindingDigest)
    (hd : targetAt a d i) (he : targetAt a e i) : d = e := by
  cases i using Fin.lastCases with
  | cast j =>
    simp only [targetAt,Fin.snoc_castSucc] at hd he
    exact blockKey_digest_injective _ _ (hd.symm.trans he)
  | last =>
    simp only [targetAt,Fin.snoc_last] at hd he
    obtain ⟨x,hx,ax⟩ := hd
    obtain ⟨y,hy,ay⟩ := he
    exact (Alias.binding_eq hx hy (ax.symm.trans ay)).1

def sourceAt (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
    (i : Fin 4) (z : A) : ByteArray :=
  let inputs : Fin 4 → ByteArray := Fin.snoc (fun j => b0Key (msg z j) (mixedScalarDST j)) (dev z).key.1
  inputs i

theorem pivot_target (H : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
    (z : A) (i : Fin 4) (reg : Alias.Registered (dev z).tail) :
    targetAt (pivot H msg dev z i) (H (sourceAt msg dev i z)) i := by
  cases i using Fin.lastCases with
  | cast j =>
    simp only [targetAt,sourceAt,pivot,Fin.snoc_castSucc]
    rfl
  | last =>
    simp only [targetAt,sourceAt,pivot,Fin.snoc_last]
    exact ⟨_,reg,rfl⟩

variable {T : Type} {Y : T → A → Type}
    {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n) (F : Finset ByteArray)
    (P : OracleComp RawSHA A) (Q : (t : T) → (a : A) → OracleComp RawSHA (Y t a))
    (msg : (t : T) → Saved (Y t) → Fin 3 → ByteArray)
    (dev : (t : T) → Saved (Y t) → DeviceFrame)
    (score : (t : T) → Saved (Y t) → Bool)

local notation "Tape" => (TableTape F n)
local notation "Table(" w ")" => sha C number (FieldCells.extend F (Prod.fst w)) (Prod.snd w)
local notation "Client(" t ")" => (both P (Q t))

def priorKeys (t : T) : Finset ByteArray :=
  Finset.univ.biUnion (fun i : Fin 4 =>
    possibleQueryKeys (queried Client(t) (sourceAt (msg t) (dev t) i)))

def interferes (t : T) (H : PublicSHA) : Prop :=
  let a := run Client(t) H
  score t a = true ∧ ¬ NoPrior H (msg t) (dev t) a

/-- All four slots, with all earlier reads charged, including issuer,
registration, refusals and repetitions. The extra lookup is for the
selected inner address and need not be an uncached read. -/
theorem four_first_hits
    (names : ByteArray → T → Prop) (unique : ∀ a t u, names a t → names a u → t = u)
    (formed : ∀ t H, let z := run Client(t) H
      score t z = true → (∀ i, names (sourceAt (msg t) (dev t) i z) t) ∧
        Alias.Registered (dev t z).tail)
    (p q : ℕ) (early : IsQueryBoundP P (fun _ => True) p)
    (late : ∀ t a, IsQueryBoundP (Q t a) (fun _ => True) q)
    (covers : ∀ t, priorKeys P Q msg dev t ⊆ F)
    (draw : ProbComp T) (ν : ℝ≥0∞) (point : ∀ t, Pr{let x ← draw}[x = t] ≤ ν) :
    Pr{let z ← (do let t ← draw
                   let w ← $ᵗ Tape
                   pure (t,w))}[interferes P Q msg dev score z.1 Table(z.2)] ≤
        4 * priorCharge p q ν := by
  let hit := fun i t (H : PublicSHA) =>
    let z := run Client(t) H
    score t z = true ∧ Prior (pivot H (msg t) (dev t) z i) z.2.1
  refine (prEvent_mono _ _ (fun z => ∃ i, hit i z.1 Table(z.2)) ?_).trans ?_
  · rintro ⟨t,w⟩ ⟨ok,blocked⟩
    unfold NoPrior at blocked
    push Not at blocked
    obtain ⟨i,present⟩ := blocked
    exact ⟨i,ok,present⟩
  rw [← show (Fintype.card (Fin 4) : ℝ≥0∞) = 4 by simp]
  refine prEvent_exists_le_card_mul _ (fun i (z : T × Tape) => hit i z.1 Table(z.2)) ?_
  intro i
  refine firstHit_le C number F P Q (fun t => sourceAt (msg t) (dev t) i) (hit i)
    names unique (fun a d => targetAt a d i) (target_unique i) ?_ p q early late ?_ draw ν point
  · intro t H
    rintro ⟨ok,a,mem,eq⟩
    obtain ⟨all,reg⟩ := formed t H ok
    have old : (run Client(t) H).2.1 = tableQueryLog P H := by rw [both_exact]
    rw [old] at mem
    refine ⟨all i,a,mem,?_⟩
    rw [eq]
    exact pivot_target H (msg t) (dev t) _ i reg
  · intro t
    apply (allQueriesSatisfy_possibleQueryKeys _).mono
    exact fun _ h => covers t (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)


end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
