-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOccupiedRows
import DeviceBinding.SharpReplayOneDraw

/-! A pool with no possible successful substitute is exhausted.
In the counted replay this adds the entire pool after earlier successes. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem exhaust {C : Type} (g : C → Bool) (n : ℕ) :
    ∀ (L : List C), L.length = n → (∀ y ∈ L, g y = false) →
      ∀ ds ∈ support (ProbComp.drawUntil g 1 L), ds.length = n := by
  induction n with
  | zero =>
    intro L hl _ ds h
    obtain rfl : L = [] := List.length_eq_zero_iff.mp hl
    simp at h
    subst ds
    rfl
  | succ n ih =>
    intro L hl bad ds h
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [ProbComp.drawUntil_cons,mem_support_bind_iff] at h
    obtain ⟨i,_,h⟩ := h
    rw [support_map] at h
    obtain ⟨rest,hr,rfl⟩ := h
    have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
    have hlen : ((x :: xs).eraseIdx i).length = n := by
      rw [List.length_eraseIdx_of_lt hi,hl]
      rfl
    rw [bad _ (List.getElem_mem hi)] at hr
    simp only [Bool.false_eq_true,ite_false] at hr
    exact congrArg Nat.succ (ih _ hlen (fun y hy => bad y (List.mem_of_mem_eraseIdx hy)) rest hr)

theorem drained {C U : Type} [DecidableEq C] [Fintype C] {n m : ℕ}
    (T : (Fin n → C) → U) (idx : Fin m → U → Option (Fin n))
    (ver : Fin m → U → C → Bool) (i : Fin m) (c : Fin n → C) (j : Fin n) (s : ℕ)
    (bad : ∀ y, y ≠ c j → goodX T idx ver i c j y = false)
    {z} (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
     (poolRound idx ver i c j)).run s)) :
    z.2 + 1 = s + Fintype.card C ∧ z.1 = none := by
  constructor
  · rw [poolRound_counted,support_map] at hz
    obtain ⟨l,hl,rfl⟩ := hz
    have len := exhaust _ _ (pool (c j)) rfl (fun y hy => bad y (mem_pool.mp hy)) l hl
    change s + l.length + 1 = _
    rw [len, Nat.add_assoc,length_pool_add_one]
  · cases e : z.1 with
    | none => rfl
    | some y =>
      obtain ⟨y,v⟩ := y
      obtain ⟨ne,rfl,hj,hv⟩ := poolRound_sound T idx ver i c j hz e
      have impossible := bad y ne
      rw [goodX,witness,ite_eq_left ⟨hj,hv⟩] at impossible
      contradiction

section
variable {Q U Y : Type} (T : Q → U)
local notation "red" => coins (S := ℕ) + counted T

theorem until_bad (M : ℕ) : ∀ {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q U) (Option Y))
    (pivot : Fin m),
    (∀ i, i < pivot → ∀ s z, z ∈ support ((simulateQ (red) (rounds i)).run s) →
      z.2 = s+1 ∧ z.1.isSome = true) →
    (∀ s z, z ∈ support ((simulateQ (red) (rounds pivot)).run s) →
      z.2 + 1 = s + M ∧ z.1 = none) →
    ∀ s z, z ∈ support ((simulateQ (red) (untilFail rounds)).run s) →
      z.2 + 1 = s+pivot.val+M
  | 0, _, pivot, _, _, _, _, _ => pivot.elim0
  | m+1, rounds, pivot, early, last, s, z, hz => by
    rw [run_untilFail_succ,mem_support_bind_iff] at hz
    obtain ⟨⟨a,k⟩,ha,hz⟩ := hz
    rcases Fin.eq_zero_or_eq_succ pivot with rfl | ⟨j,rfl⟩
    · obtain ⟨cost,off⟩ := last s _ ha
      change a = none at off
      subst a
      simp only [support_pure,Set.mem_singleton_iff] at hz
      subst z
      exact cost
    · have h := early 0 (Fin.succ_pos j) s _ ha
      change k = s+1 ∧ a.isSome = true at h
      obtain ⟨rfl,on⟩ := h
      obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp on
      rw [support_map] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      have tail := until_bad M (fun i => rounds i.succ)
        j (fun i hi => early i.succ (Fin.succ_lt_succ_iff.mpr hi)) last _ y hy
      exact tail.trans (by simp only [Fin.val_succ]; omega)
end

end DeviceBinding.SharpDate.Replay.HonestRun
