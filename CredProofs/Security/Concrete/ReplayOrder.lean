import CredProofs.Security.Concrete.TagLayout
import CredProofs.Lemmas.Probability.Shuffled

/-! §VII. Generate the replay order without replacement from the full finite word pool excluding the original reply. -/
namespace CredProofs.Security.Concrete.ReplayOrder
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest
open Lemmas.Probability.Shuffled
noncomputable section

def pool (w : Word) : List Word := (Finset.univ.erase w).toList
def shuffle (w : Word) := deck (pool w)

theorem law : Replay.randomOrder shuffle := by
  intro a
  have nd : (pool a).Nodup := Finset.nodup_toList _
  have mem (x : Word) : x ∈ pool a ↔ x ≠ a := by simp [pool]
  refine ⟨?_,Lemmas.Probability.Shuffled.uniform nd⟩
  intro xs
  rw [shuffle,perm nd]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr nd,fun y => h.mem_iff.trans (mem y)⟩
  · rintro ⟨hx,h⟩
    exact (List.perm_ext_iff_of_nodup hx nd).mpr fun y => (h y).trans (mem y).symm

end

end CredProofs.Security.Concrete.ReplayOrder
