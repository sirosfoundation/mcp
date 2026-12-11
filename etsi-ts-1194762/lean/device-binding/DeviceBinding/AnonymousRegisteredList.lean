-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredReplayRows

/-! Exact chronological contents of the native replay on an accepted center. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

private theorem evalSchedule {Q E : Type} (F : Q → E) (pick : Nat → List E → Q)
    (original : E) (jobs : List Q) (j : Nat) (newer : List E)
    (chosen : ∀ i (hi : i < jobs.length) (prev : List E),
      pick (j+i) (prev ++ [original]) = jobs[i]) :
    evalCollect F pick jobs.length j (newer ++ [original]) =
      (jobs.map F).reverse ++ newer ++ [original] := by
  induction jobs generalizing j newer with
  | nil => simp [evalCollect]
  | cons q qs ih =>
    have hq := chosen 0 (by simp) newer
    simp only [Nat.add_zero, List.getElem_cons_zero] at hq
    have tailChoice : ∀ i (hi : i < qs.length) (prev : List E),
        pick (j+1+i) (prev ++ [original]) = qs[i] := by
      intro i hi prev
      have h := chosen (i+1) (by simpa using hi) prev
      rw [show j+1+i = j+(i+1) by omega]
      exact h
    simp only [List.length_cons,evalCollect,hq]
    rw [show F q :: (newer ++ [original]) = (F q :: newer) ++ [original] from rfl,
      ih (j+1) (F q :: newer) tailChoice]
    simp [List.append_assoc]

/-- Every scheduled row appears in its specified position, even on failure
or when the wallet repeats a wire. The final list stores the newest row first. -/
theorem registeredHistory_of_center {E : Type} {limbs S T U V : Nat}
    (p : Profile) (F : PhaseIndex limbs S T U V → E) (center : E → Option Center)
    (c : Center) (hc : center (F (.inl ())) = some c) :
    evalCollect F (selectOriginal center p S T U V) (passCount p limbs S T U V) 0 [] =
      ((choices p S T U V c).map F).reverse ++ [F (.inl ())] := by
  let jobs := choices (limbs := limbs) p S T U V c
  have count : passCount p limbs S T U V = jobs.length + 1 := by
    unfold jobs
    rw [choices_length]
    cases p <;> unfold passCount <;> simp only <;> omega
  rw [count]
  change evalCollect F (selectOriginal center p S T U V) jobs.length 1 [F (.inl ())] = _
  have law := evalSchedule F (selectOriginal center p S T U V) (F (.inl ())) jobs 1 [] (by
    intro i hi prev
    rw [Nat.add_comm 1 i,selectOriginal_same,hc]
    simp [jobs,List.getElem?_eq_getElem hi])
  simpa [jobs] using law

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
