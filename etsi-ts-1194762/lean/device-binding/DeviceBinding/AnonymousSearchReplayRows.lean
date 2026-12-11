-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousFiniteReplayPlan
import DeviceBinding.AnonymousSearchPhysicalMatched

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
variable {A : Type} {limbs S T U V : Nat}
local notation "Ix" => PhaseIndex limbs S T U V

/-- At the returned original center, the public finite selector evaluates
every designated phase in chronological order and keeps every complete row. -/
theorem evalCollect_originalRows (F : PhaseIndex limbs S T U V → A) (center : A → Option Center)
    (p : Profile) (c : Center) (hit : center (F (.inl ())) = some c) :
    let jobs := choices (limbs := limbs) p S T U V c
    (evalCollect F (selectOriginal center p S T U V) (jobs.length+1) 0 []).reverse =
      F (.inl ()) :: jobs.map F := by
  intro jobs
  let original := F (.inl ())
  let pick := selectOriginal (limbs := limbs) center p S T U V
  have rest (jobs' : List Ix) (old : List Ix) (newer : List A) (parts : jobs = old ++ jobs') :
      evalCollect F pick jobs'.length (old.length+1) (newer ++ [original]) =
        (jobs'.map F).reverse ++ (newer ++ [original]) := by
    induction jobs' generalizing old newer with
    | nil => simp [evalCollect]
    | cons j js ih =>
      have chosen : pick (old.length+1) (newer ++ [original]) = j := by
        dsimp only [pick]
        rw [selectOriginal_same,show center original = some c from hit]
        change (jobs[old.length]?).getD (.inl ()) = j
        rw [parts,List.getElem?_append_right (by omega : old.length ≤ old.length)]
        simp
      simp only [List.length_cons,evalCollect,chosen,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      have h := ih (old ++ [j]) (F j :: newer) (by simpa only [List.append_assoc,List.singleton_append] using parts)
      simpa only [List.length_append,List.length_singleton,List.cons_append] using h
  have one := rest jobs [] [] rfl
  change (evalCollect F pick jobs.length 1 [original]).reverse = _
  rw [show evalCollect F pick jobs.length 1 [original] = (jobs.map F).reverse ++ [original] from one]
  simp [original]

/-- Recover public tags from the actual newest-first rows. This works with
arbitrary row payloads, including parsed failures and physical signer logs. -/
def taggedRows (p : Profile) (c : Center) (rows : List A) : List (PhaseIndex limbs S T U V × A) :=
  (choices p S T U V c).zip rows.reverse.tail

theorem taggedRows_exact (F : PhaseIndex limbs S T U V → A) (center : A → Option Center)
    (p : Profile) (c : Center) (hit : center (F (.inl ())) = some c) :
    let jobs := choices (limbs := limbs) p S T U V c
    taggedRows (limbs := limbs) (S := S) (T := T) (U := U) (V := V) p c
        (evalCollect F (selectOriginal center p S T U V) (jobs.length+1) 0 []) =
      jobs.map (fun j => (j,F j)) := by
  intro jobs
  unfold taggedRows
  rw [show (evalCollect F _ _ 0 []).reverse = _ from evalCollect_originalRows F center p c hit]
  change jobs.zip (jobs.map F) = jobs.map _
  induction jobs with
  | nil => rfl
  | cons j js ih => simpa only [List.map_cons,List.zip_cons_cons,List.cons.injEq,true_and] using ih

theorem mem_transferChoice (p : Profile) (c : Center) (j : Fin limbs) (i : Fin T) :
    (.inr (.inr (.inl (c.binding,j,i))) : Ix) ∈ choices p S T U V c := by
  simp [choices]

theorem mem_fieldChoice (p : Profile) (c : Center) (r : Option (PARoles p)) (i : Fin U) :
    (.inr (.inr (.inr (.inl (c.binding,r.map (scheduledRound p),i)))) : Ix) ∈ choices p S T U V c := by
  have mem : r.map (scheduledRound p) ∈ fieldRounds p := by
    cases p with
    | sharedBit => cases r with
                   | none => simp [fieldRounds]
                   | some j => exact nomatch j
    | separatePA =>
      cases r with
      | none => simp [fieldRounds]
      | some j =>
        simp [fieldRounds,scheduledRound]
        exact ⟨_,rfl⟩
  simp [choices,mem]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
