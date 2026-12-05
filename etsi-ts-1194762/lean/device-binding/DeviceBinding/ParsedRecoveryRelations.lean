-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkParsedRecovery

namespace DeviceBinding
open Socket

section Scan
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Search only the opening pairs the transcript supplies. Return an empty coefficient list on a miss. -/
def openingRelation [DecidableEq G] [DecidableEq F] (pg : PedGens G) (pairs : List ((F × F) × (F × F))) : List F :=
  let check := fun p : (F × F) × (F × F) => decide
    (p.1 ≠ p.2 ∧ (p.1.1 - p.2.1) • pg.Y0 + (p.1.2 - p.2.2) • pg.Y1 = 0)
  match pairs.find? check with
  | none => []
  | some (a,b) => [a.1 - b.1,a.2 - b.2]

theorem openingRelation_valid [DecidableEq G] [DecidableEq F] (pg : PedGens G) (pairs : List ((F × F) × (F × F)))
    (hit : ∃ p ∈ pairs, PedRel pg p.1 p.2) :
    IsGenRel [pg.Y0,pg.Y1] (openingRelation pg pairs) := by
  let check := fun p : (F × F) × (F × F) => decide
    (p.1 ≠ p.2 ∧ (p.1.1 - p.2.1) • pg.Y0 + (p.1.2 - p.2.2) • pg.Y1 = 0)
  unfold openingRelation
  cases h : pairs.find? check with
  | none =>
    obtain ⟨p,hp,good⟩ := hit
    exact (List.find?_eq_none.mp h p hp (decide_eq_true good)).elim
  | some p =>
    obtain ⟨a,b⟩ := p
    have ht : check (a,b) = true := List.find?_some h
    have good : PedRel pg a b := by
      unfold PedRel
      exact of_decide_eq_true ht
    change IsGenRel [pg.Y0,pg.Y1] (match pairs.find? check with
      | none => [] | some (l,r) => [l.1-r.1,l.2-r.2])
    rw [h]
    refine ⟨rfl,?_,?_⟩
    · by_contra hn
      push Not at hn
      exact good.1 (Prod.ext (sub_eq_zero.mp (hn _ (by simp))) (sub_eq_zero.mp (hn _ (by simp))))
    · simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero] using good.2

private theorem pedRel_of_equal_commit (g h : G) (a b : F × F) (ne : a ≠ b)
    (same : tomCommit g h a = tomCommit g h b) : PedRel ⟨g,h⟩ a b := by
  refine ⟨ne,?_⟩
  simp only [tomCommit_apply] at same
  simp only [sub_smul]
  rw [show (a.1 • g - b.1 • g) + (a.2 • h - b.2 • h) =
    (a.1 • g + a.2 • h) - (b.1 • g + b.2 • h) by abel, same, sub_self]
end Scan

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
  {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- From the existing parsed outcome, either the physical pair returned its valid signature, or
scanning the link and scalar-multiplication openings returns coefficients of a Tom generator relation. -/
theorem parsedRecovery_signature_or_relation [DecidableEq Tom] (hash : ByteArray → P256Scalar) (GT HT : Tom)
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (c replay aux : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (a b cert : DeviceResponses stmt.commitments.length cfg.reps)
    (forks : TransferForks c aux) (i : SMRound) (Q : P256Point)
    (outcome : ParsedRecoveryOutcome (stmt := stmt) (cfg := cfg) hash GT HT first c replay aux a b cert forks i Q) :
    let h := hash stmt.message
    let physical := smBitForkSearch p256_order_annihilates Q first.noncePoint h c.smBit replay.smBit
      (fun j => (a.sm j).alpha) (fun j => (b.sm j).alpha)
    let ops := parsedTomOpeningLists (stmt := stmt) (cfg := cfg) hash first c replay aux a b cert forks i Q
    (∃ sig, physical.1 = some sig ∧ SMBitForkCandidateValid p256_order_annihilates Q first.noncePoint h sig) ∨
      IsGenRel [GT,HT] (openingRelation ⟨GT,HT⟩ (ops.1 ++ ops.2.map fun col => (col.first,col.second))) := by
  intro h physical ops
  rcases outcome with done | link | sm
  · exact Or.inl done
  · obtain ⟨p,mem,ne,same⟩ := link
    exact Or.inr (openingRelation_valid _ _ ⟨p,List.mem_append_left _ mem,
      pedRel_of_equal_commit GT HT p.1 p.2 (fun eq => ne (congrArg Prod.fst eq)) same⟩)
  · obtain ⟨col,mem,ne,same⟩ := sm
    exact Or.inr (openingRelation_valid _ _ ⟨(col.first,col.second),
      List.mem_append_right _ (List.mem_map.mpr ⟨col,mem,rfl⟩),pedRel_of_equal_commit GT HT _ _ ne same⟩)

end DeviceBinding
