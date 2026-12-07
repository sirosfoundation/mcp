-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Agm.Proofs.RangeMeaning
import Socket.Contract

namespace DeviceBinding.DateRangePair

open Agm.Range Socket Star

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G]

/-- The responses at two different challenges determine each bit and its two openings. -/
def dividedDifference (s : Stmt G Ctx) (p q : Proof F G) : Fin (cols s) → F :=
  fun j => (p.c - q.c)⁻¹ * (lin.resp s p j - lin.resp s q j)

/-- The difference of the two verifier equations is the range relation in the group. -/
theorem dividedDifference_rel {s : Stmt G Ctx} {p q : Proof F G}
    (pair : (fs (F := F)).TranscriptPair s p q) : lin.Rel s p (dividedDifference s p q) := by
  let L := lin (F := F) (G := G) (Ctx := Ctx)
  have carry : L.carry s q = L.carry s p := (congrArg Commit.Di pair.2.2.1).symm
  have different : p.c - q.c ≠ 0 := sub_ne_zero.mpr pair.2.2.2
  intro j
  have h := congrFun (congrArg (L.row s) pair.2.2.1) j
  rw [verifier s p pair.1, verifier s q pair.2.1, rowAssemble, rowAssemble, carry] at h
  change (∑ l, L.resp s p l • L.base s (L.carry s p) j l) - p.c • L.target s (L.carry s p) j =
    (∑ l, L.resp s q l • L.base s (L.carry s p) j l) - q.c • L.target s (L.carry s p) j at h
  have diff : (∑ l, L.resp s p l • L.base s (L.carry s p) j l) -
      (∑ l, L.resp s q l • L.base s (L.carry s p) j l) = (p.c - q.c) • L.target s (L.carry s p) j := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have hh := sub_eq_sub_iff_add_eq_add.mp h
      simpa only [add_comm, add_left_comm, add_assoc] using hh)
  change (∑ l, ((p.c - q.c)⁻¹ * (L.resp s p l - L.resp s q l)) • L.base s (L.carry s p) j l) = _
  simp only [mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  rw [diff, ← mul_smul, inv_mul_cancel₀ different, one_smul]

/-- The socket gets one opening of the registered commitment and a packed value in the
    interval, or a scalar relation with a nonzero coefficient on the message generator. -/
def meaning (pg : PedGens G) : Meaning F G (Stmt G Ctx) where
  commits s := [s.D]
  iss _ ms := ms.length = 1
  Wit := Nat × F
  rel s ops w := ops = [((↑w.1 : F), w.2)] ∧ s.lo ≤ w.1 ∧ w.1 ≤ s.hi
  Brk := F × F
  breaks _ b := b.1 ≠ 0 ∧ b.1 • pg.Y0 + b.2 • pg.Y1 = 0

variable [DecidableEq F]

/-- RP-4's two branches, applied to the divided differences of the two transcripts. -/
def extract (pg : PedGens G) (s : Stmt G Ctx) (p q : Proof F G) : (meaning (F := F) (Ctx := Ctx) pg).Result :=
  let w := dividedDifference s p q
  match bitRel s w with
  | some b => .inr b
  | none =>
    let packed := s.lo + vOf s w
    let opening := svOf s w
    .inl ([((↑packed : F), opening)], (packed, opening))

/-- The typed range verifier and extractor satisfy the socket contract at the configured
    Pedersen generators. -/
theorem sound (pg : PedGens G) {s : Stmt G Ctx} (base0 : s.Y0 = pg.Y0) (base1 : s.Y1 = pg.Y1)
    {p q : Proof F G} (pair : (fs (F := F)).TranscriptPair s p q) :
    (meaning pg).Holds pg s (extract pg s p q) := by
  have rel := dividedDifference_rel pair
  unfold extract
  dsimp only
  split
  next b hb =>
    have hb' := bitRel_some rel hb
    simpa only [Meaning.Holds, meaning, base0, base1] using hb'
  next hb =>
    obtain ⟨_, upper, opening⟩ := bitRel_none_spec pair.1 rel hb
    have interval := (checks_spec pair.1).1
    change List.Forall₂ (Opens pg) [s.D]
        [(((s.lo + vOf s (dividedDifference s p q) : Nat) : F), svOf s (dividedDifference s p q))] ∧ _
    refine ⟨.cons ?_ .nil, fun _ => ⟨rfl, by omega, by omega⟩⟩
    simpa only [Opens, base0, base1] using opening

end DeviceBinding.DateRangePair
