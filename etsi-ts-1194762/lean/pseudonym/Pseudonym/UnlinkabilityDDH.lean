/-
Copyright (c) 2026 The SIROS Foundation
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# PM-DDH: classical unlinkability of pseudonym outputs

The current polynomial proof is in the `Polynomial` namespace below. It reuses the
two-mask DDH argument developed for the indexed-base construction in the first part of this file.

In the indexed-base model, one honestly sampled, hidden seed vector is shared across a finite, fixed set of distinct
verifier scopes. A public random-oracle table has one row per scope and one entry per seed
coordinate. Table indices stand for the distinct domain-separated inputs
`(DST_OP, params ++ u16(i))` of the earlier A.7.4.3 proposal. Repeated reads of a scope use the same row
and the same output. A distinguisher can choose its reads adaptively within that fixed
table. The theorem concerns this table and the pseudonym outputs only. Concrete
hash-to-curve behavior, seed sampling bias, runtime bounds and presentation transcripts
are outside this model. A user-indexed hybrid extends the result to independently
sampled hidden seeds under one shared base table.

The reduction uses one ordinary static DDH challenge `(x • g, y • g, z • g)`. With one
fresh independent uniform pair `(r,s)` per scope it sets the first base to
`r • (y • g) + s • g` and the first contribution to `r • (z • g) + s • (x • g)`.
For `z = x*y` these give a real base and contribution. For `z - x*y ≠ 0` the two
exponents form a bijective transformation of the two coins, even after adding the
other seed contributions. The reduction repairs a zero challenge secret by sampling
a fresh nonzero secret, adjusting the challenge consistently. Thus the real seed
scalars are exactly uniform nonzero as required by A.7.4.2.
-/

namespace Pseudonym.UnlinkabilityDDH

open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Uniform expectation on a finite sample space. Taking the score to be the conditional
probability of returning true also covers randomized distinguishers. -/
def average (α : Type*) [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem average_congr {α : Type*} [Fintype α] {f h : α → ℝ}
    (eq : ∀ a, f a = h a) : average α f = average α h :=
  congrArg (average α) (funext eq)

private theorem average_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average α (fun _ => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, nsmul_eq_mul, hn]

private theorem average_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : average α (fun a => f (e a)) = average β f := by
  unfold average
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

private theorem average_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    average α (fun a => average β (f a)) = average β (fun b => average α fun a => f a b) := by
  simp_rw [average, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

abbrev Nonzero (F : Type*) [Zero F] := { x : F // x ≠ 0 }

private theorem card_nonzero {F : Type*} [Zero F] [Fintype F] [DecidableEq F] :
    Fintype.card F = Fintype.card (Nonzero F) + 1 := by
  rw [← Fintype.card_congr (Equiv.optionSubtypeNe (0 : F)), Fintype.card_option]

private theorem average_zero_split {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → ℝ) :
    average F f = (f 0 + (Fintype.card (Nonzero F) : ℝ) *
      average (Nonzero F) (fun a => f a)) / (Fintype.card F : ℝ) := by
  have : Nonempty (Nonzero F) := ⟨⟨1, one_ne_zero⟩⟩
  have hn : (Fintype.card (Nonzero F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  rw [mul_comm (Fintype.card (Nonzero F) : ℝ), div_mul_cancel₀ _ hn]

/-- The nonzero-offset probability of the random branch of ordinary DDH. -/
theorem nonzeroFraction_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) =
      1 - 1 / (Fintype.card F : ℝ) := by
  have hcard : (Fintype.card F : ℝ) = (Fintype.card (Nonzero F) : ℝ) + 1 := by
    exact_mod_cast (card_nonzero (F := F))
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rw [hcard]
  ring

/-- Canonical parameter octets for the one configuration supported in A.7.4.3.
The input is the verifier identifier passing the profile's length checks. -/
def paramsOctets (verifierInput : List UInt8) : List UInt8 :=
  let config := "known-offender-matching-ssc".toUTF8.toList
  (UInt8.ofNat config.length :: config) ++ (UInt8.ofNat verifierInput.length :: verifierInput)

/-- The domain tag and message passed to the base-derivation oracle in A.7.4.3. -/
def baseOracleKey (verifierInput : List UInt8) (i : ℕ) : List UInt8 × List UInt8 :=
  ("ETSI-TS-119-476-2/BBS-CD/1/pseudonym/op".toUTF8.toList,
    paramsOctets verifierInput ++ [UInt8.ofNat (i / 256), UInt8.ofNat (i % 256)])

/-- For an injective assignment of verifier identifiers to scope rows, each
profile coordinate uses its own random-oracle input. Equal scope/coordinate pairs
use the same input. -/
theorem baseOracleKey_injective {Scope : Type*} {k : ℕ} (hk : k + 1 ≤ 64)
    (verifierInput : Scope → List UInt8) (hscope : Function.Injective verifierInput) :
    Function.Injective fun p : Scope × Fin (k + 1) => baseOracleKey (verifierInput p.1) p.2 := by
  intro p q h
  have hmsg := congrArg Prod.snd h
  change paramsOctets (verifierInput p.1) ++ [_, _] =
    paramsOctets (verifierInput q.1) ++ [_, _] at hmsg
  obtain ⟨hparams, hindex⟩ := List.append_inj' hmsg (by simp)
  have hs : p.1 = q.1 := by
    apply hscope
    unfold paramsOctets at hparams
    exact (List.cons.inj ((List.append_right_inj _).mp hparams)).2
  have hi : p.2 = q.2 := by
    apply Fin.ext
    have hp : p.2.val < 256 := p.2.isLt.trans_le (hk.trans (by decide))
    have hq : q.2.val < 256 := q.2.isLt.trans_le (hk.trans (by decide))
    have hl := congrArg UInt8.toNat (List.singleton_inj.mp ((List.cons.inj hindex).2))
    simpa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using hl
  exact Prod.ext hs hi

variable {F G Scope : Type*} {k : ℕ}
variable [Field F] [Fintype F] [DecidableEq F]
variable [AddCommGroup G] [Module F G] [DecidableEq G]
variable [Fintype Scope] [DecidableEq Scope]

/-- The public group elements within this one-user output game. -/
structure OutputView (Scope G : Type*) (k : ℕ) where
  bases : Scope → Fin (k + 1) → G
  pseudonym : Scope → G

namespace OutputView

/-- Return the stable pseudonym point at the scope, applying A.7.4.3 identity rejection.
The underlying random-oracle bases remain public on either result. -/
def accepted [Zero G] (view : OutputView Scope G k) (scope : Scope) : Option G :=
  if (∀ i, view.bases scope i ≠ 0) ∧ view.pseudonym scope ≠ 0
  then some (view.pseudonym scope) else none

/-- Apply the specified public point encoding after the profile's rejection checks.
Identical scopes produce identical answers even if they occur multiple times. -/
def readAccepted {Octets : Type*} [Zero G]
    (view : OutputView Scope G k) (encode : G → Octets) (requests : List Scope) :
    List (Option Octets) :=
  requests.map fun scope => (view.accepted scope).map encode

/-- Give the distinguisher the whole public base table and access to the profile's
encoded pseudonym outputs, including visible rejections. -/
def scoreAccepted {Octets : Type*} [Zero G] (encode : G → Octets)
    (score : (Scope → Fin (k + 1) → G) → (Scope → Option Octets) → ℝ)
    (view : OutputView Scope G k) : ℝ :=
  score view.bases fun scope => (view.accepted scope).map encode

end OutputView

private def tailMask (seed : Fin k → Nonzero F) (otherBases : Scope → Fin k → F)
    (scope : Scope) : F :=
  ∑ i, (seed i : F) * otherBases scope i

private def exponentView (g : G) (otherBases : Scope → Fin k → F)
    (firstAndOutput : Scope → F × F) : OutputView Scope G k where
  bases scope := Fin.cons ((firstAndOutput scope).1 • g) (fun i => otherBases scope i • g)
  pseudonym scope := (firstAndOutput scope).2 • g

/-- Real pseudonym points for the sampled base row exponents and seed coordinates. -/
def realView (g : G) (x : Nonzero F) (tail : Fin k → Nonzero F)
    (otherBases : Scope → Fin k → F) (coins : Scope → F × F) : OutputView Scope G k :=
  exponentView g otherBases fun scope =>
    let base := (coins scope).1
    (base, (x : F) * base + tailMask tail otherBases scope)

variable (F) in
/-- The real experiment from A.7.4.3 uses the same hidden nonzero seed at every scope
and an independent uniformly sampled public base per scope and coordinate. -/
def realGame
    (g : G) (score : OutputView Scope G k → ℝ) : ℝ :=
  average (Nonzero F) fun x =>
    average (Fin k → Nonzero F) fun tail =>
      average (Scope → Fin k → F) fun otherBases =>
        average (Scope → F × F) fun coins => score (realView g x tail otherBases coins)

variable (F) in
/-- In the ideal experiment each scope gets an independent uniform output point, with
the same public random-oracle base sampling. The same row defines all repeated queries. -/
def idealGame
    (g : G) (score : OutputView Scope G k → ℝ) : ℝ :=
  average (Scope → Fin k → F) fun otherBases =>
    average (Scope → F × F) fun coins => score (exponentView g otherBases coins)

variable (F) in
/-- The ordinary static DDH real experiment. -/
def ddhReal (g : G) (score : G → G → G → ℝ) : ℝ :=
  average F fun x => average F fun y => score (x • g) (y • g) ((x * y) • g)

variable (F) in
/-- The ordinary static DDH random experiment. -/
def ddhRandom (g : G) (score : G → G → G → ℝ) : ℝ :=
  average F fun x => average F fun y => average F fun z => score (x • g) (y • g) (z • g)

private def challengeView (g X Y T : G) (tail : Fin k → Nonzero F)
    (otherBases : Scope → Fin k → F) (coins : Scope → F × F) :
    OutputView Scope G k where
  bases scope := Fin.cons ((coins scope).1 • Y + (coins scope).2 • g)
    (fun i => otherBases scope i • g)
  pseudonym scope := (coins scope).1 • T + (coins scope).2 • X +
    ∑ i, (tail i : F) • (otherBases scope i • g)

variable (F) in
/-- Reduce a pseudonym output distinguisher to a single static DDH challenge.
If the secret exponent of `X` is zero, the group test `X = 0` detects it and we
replace it with an independently sampled uniform nonzero scalar. The adjustment
adds the corresponding multiple of `Y` to `T` and requires no discrete logarithm. -/
def reduction (g : G)
    (score : OutputView Scope G k → ℝ) (X Y T : G) : ℝ :=
  average (Nonzero F) fun replacement =>
    let X' := if X = 0 then (replacement : F) • g else X
    let T' := if X = 0 then T + (replacement : F) • Y else T
    average (Fin k → Nonzero F) fun tail =>
      average (Scope → Fin k → F) fun otherBases =>
        average (Scope → F × F) fun coins =>
          score (challengeView g X' Y T' tail otherBases coins)

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
/-- The real output point is the profile's scalar-weighted sum of the public row. -/
theorem realView_dot (g : G) (x : Nonzero F) (tail : Fin k → Nonzero F)
    (otherBases : Scope → Fin k → F) (coins : Scope → F × F) (scope : Scope) :
    (realView g x tail otherBases coins).pseudonym scope =
      ∑ i : Fin (k + 1), ((Fin.cons (α := fun _ => Nonzero F) x tail i) : F) •
        (realView g x tail otherBases coins).bases scope i := by
  rw [Fin.sum_univ_succ]
  simp [realView, exponentView, tailMask, add_smul, Finset.sum_smul, mul_smul]

private def realCoins (y : F) : F × F ≃ F × F where
  toFun p := (p.1 * y + p.2, p.1)
  invFun p := (p.2, p.1 - p.2 * y)
  left_inv p := by simp
  right_inv p := by
    apply Prod.ext
    · simp
    · rfl

private def randomCoins (x y d mask : F) (hd : d ≠ 0) : F × F ≃ F × F where
  toFun p := let a := p.1 * y + p.2; (a, x * a + p.1 * d + mask)
  invFun p := let r := (p.2 - x * p.1 - mask) / d; (r, p.1 - r * y)
  left_inv p := by
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · dsimp
      field_simp
      ring
  right_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      field_simp
      ring

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem challengeView_exponents (g : G) (x y d : F) (tail : Fin k → Nonzero F)
    (otherBases : Scope → Fin k → F) (coins : Scope → F × F) :
    challengeView g (x • g) (y • g) ((x * y + d) • g) tail otherBases coins =
      exponentView g otherBases fun scope =>
        let a := (coins scope).1 * y + (coins scope).2
        (a, x * a + (coins scope).1 * d + tailMask tail otherBases scope) := by
  unfold challengeView exponentView
  congr 1
  · funext scope
    simp [← add_smul, ← mul_smul]
  · funext scope
    simp only [tailMask, ← mul_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    ring

omit [DecidableEq F] [DecidableEq G] in
private theorem real_coins_law (g : G) (x : Nonzero F) (y : F) (tail : Fin k → Nonzero F)
    (otherBases : Scope → Fin k → F) (score : OutputView Scope G k → ℝ) :
    average (Scope → F × F) (fun coins =>
      score (challengeView g ((x : F) • g) (y • g)
        (((x : F) * y + 0) • g) tail otherBases coins)) =
    average (Scope → F × F) (fun coins => score (realView g x tail otherBases coins)) := by
  let e : (Scope → F × F) ≃ (Scope → F × F) := Equiv.piCongrRight fun _ => realCoins y
  rw [← average_equiv e (fun coins => score (realView g x tail otherBases coins))]
  apply average_congr
  intro coins
  rw [challengeView_exponents]
  simp [realView, e, realCoins]

omit [DecidableEq F] [DecidableEq G] in
private theorem random_coins_law (g : G) (x : Nonzero F) (y d : F) (hd : d ≠ 0)
    (tail : Fin k → Nonzero F) (otherBases : Scope → Fin k → F) (score : OutputView Scope G k → ℝ) :
    average (Scope → F × F) (fun coins =>
      score (challengeView g ((x : F) • g) (y • g)
        (((x : F) * y + d) • g) tail otherBases coins)) =
    average (Scope → F × F) (fun coins => score (exponentView g otherBases coins)) := by
  let e : (Scope → F × F) ≃ (Scope → F × F) :=
    Equiv.piCongrRight fun scope => randomCoins (x : F) y d (tailMask tail otherBases scope) hd
  rw [← average_equiv e (fun coins => score (exponentView g otherBases coins))]
  apply average_congr
  intro coins
  rw [challengeView_exponents]
  rfl

private def repairedSeed (x : F) (replacement : Nonzero F) : Nonzero F :=
  if hz : x = 0 then replacement else ⟨x, hz⟩

private theorem repairedSeed_law (f : Nonzero F → ℝ) :
    average F (fun x => average (Nonzero F) fun h => f (repairedSeed x h)) =
      average (Nonzero F) f := by
  have : Nonempty (Nonzero F) := ⟨⟨1, one_ne_zero⟩⟩
  rw [average_zero_split]
  have h (a : Nonzero F) :
      (average (Nonzero F) fun h => f (repairedSeed (a : F) h)) = f a := by
    simp only [repairedSeed, dite_eq_right a.property, Subtype.coe_eta, average_const]
  simp_rw [h, repairedSeed, dite_true]
  have hcard : (Fintype.card F : ℝ) = (Fintype.card (Nonzero F) : ℝ) + 1 := by
    exact_mod_cast (card_nonzero (F := F))
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rw [hcard]
  ring

omit [Fintype F] in
private theorem adjustChallenge_eq (g : G) (hg : Function.Injective fun a : F => a • g)
    (x y d : F) (replacement : Nonzero F) :
    (if x • g = 0 then (replacement : F) • g else x • g) =
      (repairedSeed x replacement : F) • g ∧
    (if x • g = 0 then (x * y + d) • g + (replacement : F) • (y • g)
      else (x * y + d) • g) =
      (((repairedSeed x replacement : F) * y + d) • g) := by
  have hzero : x • g = 0 ↔ x = 0 := by
    constructor
    · intro h
      apply hg
      simpa using h
    · intro h
      simp [h]
  by_cases hx : x = 0
  · subst x
    simp [repairedSeed, ← mul_smul, ← add_smul, add_comm]
  · simp [hzero, repairedSeed, hx]

private def realWithHead (g : G) (score : OutputView Scope G k → ℝ) (x : Nonzero F) : ℝ :=
  average (Fin k → Nonzero F) fun tail =>
    average (Scope → Fin k → F) fun otherBases =>
      average (Scope → F × F) fun coins => score (realView g x tail otherBases coins)

private theorem reduced_fixed_offset (g : G) (hg : Function.Injective fun a : F => a • g)
    (score : OutputView Scope G k → ℝ) (x y d : F) :
    reduction F g score (x • g) (y • g) ((x * y + d) • g) =
      if d = 0 then average (Nonzero F) (fun h => realWithHead g score (repairedSeed x h))
      else idealGame F g score := by
  have : Nonempty (Nonzero F) := ⟨⟨1, one_ne_zero⟩⟩
  unfold reduction
  simp only
  by_cases hd : d = 0
  · subst d
    rw [ite_eq_left rfl]
    apply average_congr
    intro replacement
    obtain ⟨hX, hT⟩ := adjustChallenge_eq g hg x y 0 replacement
    rw [hX, hT]
    unfold realWithHead
    apply average_congr
    intro tail
    apply average_congr
    intro otherBases
    exact real_coins_law g (repairedSeed x replacement) y tail otherBases score
  · rw [ite_eq_right hd, ← average_const (α := Nonzero F) (idealGame F g score)]
    apply average_congr
    intro replacement
    obtain ⟨hX, hT⟩ := adjustChallenge_eq g hg x y d replacement
    rw [hX, hT, ← average_const (α := Fin k → Nonzero F) (idealGame F g score)]
    apply average_congr
    intro tail
    unfold idealGame
    apply average_congr
    intro otherBases
    exact random_coins_law g (repairedSeed x replacement) y d hd tail otherBases score

private theorem reduced_offset_law (g : G) (hg : Function.Injective fun a : F => a • g)
    (score : OutputView Scope G k → ℝ) (d : F) :
    (average F fun x => average F fun y =>
      reduction F g score (x • g) (y • g) ((x * y + d) • g)) =
      if d = 0 then realGame F g score else idealGame F g score := by
  simp_rw [reduced_fixed_offset g hg score, average_const]
  by_cases hd : d = 0
  · simp only [ite_eq_left hd]
    exact repairedSeed_law (realWithHead g score)
  · simp only [ite_eq_right hd, average_const]

/-- The reduction's real DDH branch has exactly the real pseudonym output law. -/
theorem ddhReal_reduction (g : G) (hg : Function.Injective fun a : F => a • g)
    (score : OutputView Scope G k → ℝ) :
    ddhReal F g (reduction F g score) = realGame F g score := by
  simpa [ddhReal] using reduced_offset_law g hg score (0 : F)

omit [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem ddhRandom_of_offsets (g : G) (score : G → G → G → ℝ)
    (real ideal : ℝ) (hoffset : ∀ d : F,
      (average F fun x => average F fun y => score (x • g) (y • g) ((x * y + d) • g)) =
        if d = 0 then real else ideal) :
    ddhRandom F g score =
      (real + (Fintype.card (Nonzero F) : ℝ) * ideal) / (Fintype.card F : ℝ) := by
  calc
    _ = average F (fun x => average F fun y => average F fun d =>
        score (x • g) (y • g) ((x * y + d) • g)) := by
      unfold ddhRandom
      apply average_congr
      intro x
      apply average_congr
      intro y
      let e : F ≃ F :=
        ⟨fun d => x * y + d, fun z => z - x * y, by intro a; ring, by intro a; ring⟩
      exact (average_equiv e (fun z => score (x • g) (y • g) (z • g))).symm
    _ = average F (fun d => average F fun x => average F fun y =>
        score (x • g) (y • g) ((x * y + d) • g)) := by
      let f (x y d : F) := score (x • g) (y • g) ((x * y + d) • g)
      change (average F fun x => average F fun y => average F (f x y)) = _
      calc
        _ = average F (fun x => average F fun d => average F fun y => f x y d) :=
          average_congr fun x => average_comm (f x)
        _ = _ := average_comm (fun x d => average F fun y => f x y d)
    _ = _ := by
      simp_rw [hoffset]
      rw [average_zero_split]
      have : Nonempty (Nonzero F) := ⟨⟨1, one_ne_zero⟩⟩
      have h (a : Nonzero F) :
          (if (a : F) = 0 then real else ideal) =
            ideal := ite_eq_right a.property
      simp_rw [h, ite_true, average_const]

/-- The random DDH branch is the ideal game except on its single degenerate
    offset `z - x*y = 0`, when it has the real game law. -/
theorem ddhRandom_reduction (g : G) (hg : Function.Injective fun a : F => a • g)
    (score : OutputView Scope G k → ℝ) :
    ddhRandom F g (reduction F g score) =
      (realGame F g score + (Fintype.card (Nonzero F) : ℝ) * idealGame F g score) /
        (Fintype.card F : ℝ) :=
  ddhRandom_of_offsets g _ _ _ (reduced_offset_law g hg score)

omit [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem scaled_abs_diff (real ideal : ℝ) :
    |real - (real + (Fintype.card (Nonzero F) : ℝ) * ideal) / (Fintype.card F : ℝ)| =
      ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) * |real - ideal| := by
  have hcard : (Fintype.card F : ℝ) = (Fintype.card (Nonzero F) : ℝ) + 1 := by
    exact_mod_cast (card_nonzero (F := F))
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hrewrite :
      real -
        (real + (Fintype.card (Nonzero F) : ℝ) * ideal) /
          (Fintype.card F : ℝ) =
      ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) *
        (real - ideal) := by
    field_simp
    rw [hcard]
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- PM-DDH. One DDH distinguisher has the pseudonym output distinguisher's advantage
multiplied by the nonzero-offset probability. The loss is independent of the number of
scopes and the number of seed coordinates. The hypothesis on `g` makes its scalar
encoding bijective, so ideal pseudonym points are uniform in the whole group. -/
theorem pm_ddh (g : G) (hg : Function.Bijective fun a : F => a • g)
    (score : OutputView Scope G k → ℝ) :
    |ddhReal F g (reduction F g score) - ddhRandom F g (reduction F g score)| =
      ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) *
        |realGame F g score - idealGame F g score| := by
  rw [ddhReal_reduction g hg.injective, ddhRandom_reduction g hg.injective]
  exact scaled_abs_diff (F := F) _ _

/-- The same one-challenge reduction applies to the actual acceptance adapter.
The ideal game draws independent uniform group points then applies the same
base and output identity checks as the real game. -/
theorem pm_ddh_accepted {Octets : Type*} (g : G) (hg : Function.Bijective fun a : F => a • g)
    (encode : G → Octets)
    (score : (Scope → Fin (k + 1) → G) → (Scope → Option Octets) → ℝ) :
    let A := OutputView.scoreAccepted encode score
    |ddhReal F g (reduction F g A) - ddhRandom F g (reduction F g A)| =
      (1 - 1 / (Fintype.card F : ℝ)) * |realGame F g A - idealGame F g A| := by
  dsimp only
  rw [pm_ddh g hg, nonzeroFraction_eq]

section MultipleUsers

variable {users : ℕ}

private theorem average_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    average (α × β) f = average α (fun a => average β fun b => f (a, b)) := by
  unfold average
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  ring

private theorem average_function_pair {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Fintype β] (score : (I → α × β) → ℝ) :
    average (I → α × β) score =
      average (I → α) (fun f => average (I → β) fun h => score fun i => (f i, h i)) := by
  let e : (I → α × β) ≃ ((I → α) × (I → β)) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = average ((I → α) × (I → β)) (fun p => score fun i => (p.1 i, p.2 i)) :=
      average_equiv e _
    _ = _ := average_prod _

private theorem average_update {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Nonempty α] (j : I) (score : (I → α) → ℝ) :
    average (I → α) (fun f => average α fun a => score (Function.update f j a)) =
      average (I → α) score := by
  let swap (p : (I → α) × α) := (Function.update p.1 j p.2, p.1 j)
  have he : Function.Involutive swap := by
    intro p
    apply Prod.ext
    · funext i
      by_cases hi : i = j <;> simp [swap, hi]
    · simp [swap]
  let e : ((I → α) × α) ≃ ((I → α) × α) := ⟨swap, swap, he, he⟩
  calc
    _ = average ((I → α) × α) (fun p => score (e p).1) := (average_prod _).symm
    _ = average ((I → α) × α) (fun p => score p.1) := average_equiv e (fun p => score p.1)
    _ = _ := by rw [average_prod]; simp only [average_const]

private theorem average_update_fst {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Nonempty α] [Fintype β] (j : I) (score : (I → α) × β → ℝ) :
    average ((I → α) × β)
        (fun p => average α fun a => score (Function.update p.1 j a, p.2)) =
      average ((I → α) × β) score := by
  rw [average_prod, average_prod]
  calc
    _ = average β (fun b => average (I → α) fun f =>
        average α fun a => score (Function.update f j a, b)) := average_comm _
    _ = average β (fun b => average (I → α) fun f => score (f, b)) :=
      average_congr fun b => average_update j fun f => score (f, b)
    _ = _ := (average_comm _).symm

private theorem average_update_snd {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Nonempty α] [Fintype β] (j : I) (score : β × (I → α) → ℝ) :
    average (β × (I → α))
        (fun p => average α fun a => score (p.1, Function.update p.2 j a)) =
      average (β × (I → α)) score := by
  rw [average_prod, average_prod]
  exact average_congr fun b => average_update j fun f => score (b, f)

private theorem average_affine {α : Type*} [Fintype α] (f h : α → ℝ) (c d : ℝ) :
    average α (fun a => (f a + c * h a) / d) =
      (average α f + c * average α h) / d := by
  simp only [average, div_eq_mul_inv]
  simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- All users share the same public base table, while each user has its own output row. -/
abbrev UsersScore (Scope G : Type*) (k users : ℕ) :=
  (Scope → Fin (k + 1) → G) → (Fin users → Scope → G) → ℝ

private abbrev UserSeed (F : Type*) [Zero F] (k : ℕ) :=
  Nonzero F × (Fin k → Nonzero F)

private abbrev UserEnvironment (F Scope : Type*) [Zero F] (k users : ℕ) :=
  (Fin users → UserSeed F k) × (Fin users → Scope → F)

private instance : Nonempty (UserSeed F k) :=
  ⟨(⟨1, one_ne_zero⟩, fun _ => ⟨1, one_ne_zero⟩)⟩

private def publicBases (g : G) (otherBases : Scope → Fin k → F) (firstBases : Scope → F) :
    Scope → Fin (k + 1) → G :=
  fun scope => Fin.cons (firstBases scope • g) (fun i => otherBases scope i • g)

private def userOutputs (g : G) (cut : ℕ) (env : UserEnvironment F Scope k users)
    (bases : Scope → Fin (k + 1) → G) : Fin users → Scope → G :=
  fun u scope => if (u : ℕ) < cut then env.2 u scope • g else
    ∑ i : Fin (k + 1),
      ((Fin.cons (α := fun _ => Nonzero F) (env.1 u).1 (env.1 u).2 i) : F) • bases scope i

variable (F) in
/-- In hybrid `cut`, users below the cut have independent uniform output points per
scope. All other users have honestly sampled independent hidden seed vectors and
compute their pseudonyms using the same public bases. -/
def usersGame (g : G) (cut : ℕ) (score : UsersScore Scope G k users) : ℝ :=
  average (UserEnvironment F Scope k users) fun env =>
    average (Scope → Fin k → F) fun otherBases =>
      average (Scope → F) fun firstBases =>
        let bases := publicBases g otherBases firstBases
        score bases (userOutputs g cut env bases)

private def oneUserScore (g : G) (target : Fin users) (env : UserEnvironment F Scope k users)
    (score : UsersScore Scope G k users) (view : OutputView Scope G k) : ℝ :=
  score view.bases
    (Function.update (userOutputs g target.val env view.bases) target view.pseudonym)

variable (F) in
/-- One static DDH distinguisher for the adjacent step switching the target user's
whole output row. Other real users are evaluated directly on the same challenge bases. -/
def usersReduction (g : G) (target : Fin users) (score : UsersScore Scope G k users)
    (X Y T : G) : ℝ :=
  average (UserEnvironment F Scope k users) fun env =>
    reduction F g (oneUserScore g target env score) X Y T

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem oneUserScore_real (g : G) (target : Fin users)
    (env : UserEnvironment F Scope k users) (score : UsersScore Scope G k users)
    (seed : UserSeed F k) (otherBases : Scope → Fin k → F) (firstBases : Scope → F) :
    oneUserScore g target env score
      (realView g seed.1 seed.2 otherBases fun scope => (firstBases scope, 0)) =
    score (publicBases g otherBases firstBases)
      (userOutputs g target.val (Function.update env.1 target seed, env.2)
        (publicBases g otherBases firstBases)) := by
  unfold oneUserScore
  change score (publicBases g otherBases firstBases) _ = _
  congr 1
  funext u scope
  by_cases hu : u = target
  · subst u
    rw [Function.update_self]
    simp only [userOutputs, lt_irrefl, ite_false, Function.update_self]
    exact realView_dot g seed.1 seed.2 otherBases (fun scope => (firstBases scope, 0)) scope
  · simp only [Function.update_of_ne hu, userOutputs]
    rfl

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem oneUserScore_ideal (g : G) (target : Fin users)
    (env : UserEnvironment F Scope k users) (score : UsersScore Scope G k users)
    (otherBases : Scope → Fin k → F) (firstBases outputRow : Scope → F) :
    oneUserScore g target env score
      (exponentView g otherBases fun scope => (firstBases scope, outputRow scope)) =
    score (publicBases g otherBases firstBases)
      (userOutputs g (target.val + 1) (env.1, Function.update env.2 target outputRow)
        (publicBases g otherBases firstBases)) := by
  unfold oneUserScore
  change score (publicBases g otherBases firstBases) _ = _
  congr 1
  funext u scope
  by_cases hu : u = target
  · subst u
    simp [userOutputs, exponentView]
  · have hn : u.val ≠ target.val := fun h => hu (Fin.ext h)
    have hcut : u.val < target.val + 1 ↔ u.val < target.val := by omega
    simp only [Function.update_of_ne hu, userOutputs, hcut]
    rfl

omit [DecidableEq G] in
private theorem usersGame_real_replacement (g : G) (target : Fin users)
    (score : UsersScore Scope G k users) :
    average (UserEnvironment F Scope k users)
        (fun env => realGame F g (oneUserScore g target env score)) =
      usersGame F g target.val score := by
  let f (env : UserEnvironment F Scope k users) :=
    average (Scope → Fin k → F) fun otherBases =>
      average (Scope → F) fun firstBases =>
        let bases := publicBases g otherBases firstBases
        score bases (userOutputs g target.val env bases)
  calc
    _ = average (UserEnvironment F Scope k users) (fun env =>
        average (UserSeed F k) fun seed => f (Function.update env.1 target seed, env.2)) := by
      apply average_congr
      intro env
      unfold realGame f
      rw [average_prod]
      apply average_congr
      intro x
      apply average_congr
      intro tail
      apply average_congr
      intro otherBases
      rw [average_function_pair]
      apply average_congr
      intro firstBases
      have h (second : Scope → F) :
          oneUserScore g target env score
            (realView g x tail otherBases fun scope => (firstBases scope, second scope)) =
          oneUserScore g target env score
            (realView g x tail otherBases fun scope => (firstBases scope, 0)) := rfl
      simp only [h, average_const]
      exact oneUserScore_real g target env score (x, tail) otherBases firstBases
    _ = _ := average_update_fst target f

omit [DecidableEq G] in
private theorem usersGame_ideal_replacement (g : G) (target : Fin users)
    (score : UsersScore Scope G k users) :
    average (UserEnvironment F Scope k users)
        (fun env => idealGame F g (oneUserScore g target env score)) =
      usersGame F g (target.val + 1) score := by
  let f (env : UserEnvironment F Scope k users) (otherBases : Scope → Fin k → F)
      (firstBases : Scope → F) :=
    let bases := publicBases g otherBases firstBases
    score bases (userOutputs g (target.val + 1) env bases)
  calc
    _ = average (UserEnvironment F Scope k users) (fun env =>
        average (Scope → F) fun outputRow => average (Scope → Fin k → F) fun otherBases =>
          average (Scope → F) fun firstBases =>
            f (env.1, Function.update env.2 target outputRow) otherBases firstBases) := by
      apply average_congr
      intro env
      simp only [idealGame, average_function_pair, oneUserScore_ideal]
      let h (otherBases : Scope → Fin k → F) (firstBases outputRow : Scope → F) :=
        f (env.1, Function.update env.2 target outputRow) otherBases firstBases
      change (average _ fun otherBases => average _ fun firstBases => average _ (h otherBases firstBases)) = _
      calc
        _ = average (Scope → Fin k → F) (fun otherBases =>
            average (Scope → F) fun outputRow => average (Scope → F) fun firstBases =>
              h otherBases firstBases outputRow) := average_congr fun otherBases => average_comm (h otherBases)
        _ = _ := average_comm _
    _ = _ := average_update_snd target (fun env =>
      average (Scope → Fin k → F) fun otherBases =>
        average (Scope → F) fun firstBases => f env otherBases firstBases)

omit [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem ddhReal_average {E : Type*} [Fintype E] (g : G)
    (score : E → G → G → G → ℝ) :
    ddhReal F g (fun X Y T => average E fun e => score e X Y T) =
      average E (fun e => ddhReal F g (score e)) := by
  let f (x y : F) (e : E) := score e (x • g) (y • g) ((x * y) • g)
  change (average F fun x => average F fun y => average E (f x y)) = _
  calc
    _ = average F (fun x => average E fun e => average F fun y => f x y e) :=
      average_congr fun x => average_comm (f x)
    _ = _ := average_comm _

omit [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem ddhRandom_average {E : Type*} [Fintype E] (g : G)
    (score : E → G → G → G → ℝ) :
    ddhRandom F g (fun X Y T => average E fun e => score e X Y T) =
      average E (fun e => ddhRandom F g (score e)) := by
  let f (x y z : F) (e : E) := score e (x • g) (y • g) (z • g)
  change (average F fun x => average F fun y => average F fun z => average E (f x y z)) = _
  calc
    _ = average F (fun x => average F fun y => average E fun e => average F fun z => f x y z e) :=
      average_congr fun x => average_congr fun y => average_comm (f x y)
    _ = average F (fun x => average E fun e => average F fun y => average F fun z => f x y z e) :=
      average_congr fun x => average_comm _
    _ = _ := average_comm _

/-- The target user's replacement has the ordinary DDH real branch as its starting law. -/
theorem usersDDHReal (g : G) (hg : Function.Injective fun a : F => a • g)
    (target : Fin users) (score : UsersScore Scope G k users) :
    ddhReal F g (usersReduction F g target score) = usersGame F g target.val score := by
  unfold usersReduction
  rw [ddhReal_average]
  simp_rw [ddhReal_reduction g hg]
  exact usersGame_real_replacement g target score

/-- The target user's replacement has the usual degenerate offset in the random DDH branch. -/
theorem usersDDHRandom (g : G) (hg : Function.Injective fun a : F => a • g)
    (target : Fin users) (score : UsersScore Scope G k users) :
    ddhRandom F g (usersReduction F g target score) =
      (usersGame F g target.val score +
        (Fintype.card (Nonzero F) : ℝ) * usersGame F g (target.val + 1) score) /
        (Fintype.card F : ℝ) := by
  unfold usersReduction
  rw [ddhRandom_average]
  simp_rw [ddhRandom_reduction g hg]
  rw [average_affine, usersGame_real_replacement, usersGame_ideal_replacement]

private theorem adjacent_advantage (g : G) (hg : Function.Injective fun a : F => a • g)
    (target : Fin users) (score : UsersScore Scope G k users) :
    |ddhReal F g (usersReduction F g target score) -
        ddhRandom F g (usersReduction F g target score)| =
      ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) *
        |usersGame F g target.val score - usersGame F g (target.val + 1) score| := by
  rw [usersDDHReal g hg, usersDDHRandom g hg]
  exact scaled_abs_diff (F := F) _ _

private theorem abs_le_adjacent_sum (f : ℕ → ℝ) (n : ℕ) :
    |f 0 - f n| ≤ ∑ j ∈ Finset.range n, |f j - f (j + 1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show f 0 - f (n + 1) = (f 0 - f n) + (f n - f (n + 1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ih _)

/-- The multi-user hybrid uses one static DDH reduction per user and has no scope-count
factor. Every intermediate game retains one shared base table for all users. -/
theorem pm_ddh_users (g : G) (hg : Function.Bijective fun a : F => a • g)
    (score : UsersScore Scope G k users) :
    (1 - 1 / (Fintype.card F : ℝ)) *
        |usersGame F g 0 score - usersGame F g users score| ≤
      ∑ j : Fin users, |ddhReal F g (usersReduction F g j score) -
        ddhRandom F g (usersReduction F g j score)| := by
  rw [← nonzeroFraction_eq (F := F)]
  simp_rw [adjacent_advantage g hg.injective]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun j =>
    |usersGame F g j score - usersGame F g (j + 1) score|]
  apply mul_le_mul_of_nonneg_left (abs_le_adjacent_sum (fun j => usersGame F g j score) users)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- If every target reduction has DDH advantage at most `ε`, the total loss is `users * ε`. -/
theorem pm_ddh_users_bound (g : G) (hg : Function.Bijective fun a : F => a • g)
    (score : UsersScore Scope G k users) (ε : ℝ)
    (h : ∀ j : Fin users, |ddhReal F g (usersReduction F g j score) -
      ddhRandom F g (usersReduction F g j score)| ≤ ε) :
    (1 - 1 / (Fintype.card F : ℝ)) *
      |usersGame F g 0 score - usersGame F g users score| ≤ (users : ℝ) * ε := by
  apply (pm_ddh_users g hg score).trans
  calc
    _ ≤ ∑ _j : Fin users, ε := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [nsmul_eq_mul]

/-- Multi-user unlinkability for encoded outputs with per-user and per-scope identity
rejection. The public bases are still shared across all users in both games. -/
theorem pm_ddh_users_accepted {Octets : Type*} (g : G) (hg : Function.Bijective fun a : F => a • g)
    (encode : G → Octets)
    (score : (Scope → Fin (k + 1) → G) → (Fin users → Scope → Option Octets) → ℝ) :
    let A : UsersScore Scope G k users := fun bases outputs =>
      score bases fun u scope => ((OutputView.mk bases (outputs u)).accepted scope).map encode
    (1 - 1 / (Fintype.card F : ℝ)) * |usersGame F g 0 A - usersGame F g users A| ≤
      ∑ j : Fin users, |ddhReal F g (usersReduction F g j A) -
        ddhRandom F g (usersReduction F g j A)| := by
  dsimp only
  exact pm_ddh_users g hg _

end MultipleUsers

/-!
## PM-DDH for polynomial evaluation

Each row stands for a distinct, fixed canonical `params` input under one ciphersuite.
The base oracle receives that input with the domain `nym_api_id`, the ciphersuite ID
followed by `H2G_HM2S_PSEUDONYM_`. The scalar oracle receives the same input with
`nym_api_id` followed by `VECT_NYM_SECRETS` as its domain. The admissible public
setup models these oracles by an independent uniform nonidentity base and an
independent uniform field element at each row. Repeated reads reuse the same row
and pseudonym. The score can implement adaptive reads within this fixed table.

The real user keeps one seed of `k + 1` independently sampled nonzero coefficients,
shared across the rows. The ideal user's output points are independently uniform in the
whole group before applying the public acceptance rule. A visible rejection is a
result of this adapter, and the games take expectations without conditioning on it.
The theorem's view consists of the public scope table and outputs. Presentation
transcripts, proof mask checks and concrete oracle implementations require their
own models.
-/

namespace Polynomial

/-- The constant coefficient and the remaining coefficients in increasing order. -/
abbrev Seed (F : Type*) [Zero F] (k : ℕ) := Nonzero F × (Fin k → Nonzero F)

/-- The terms of positive degree in the seed polynomial. -/
def tailValue (tail : Fin k → Nonzero F) (z : F) : F :=
  ∑ i : Fin k, (tail i : F) * z ^ (i.val + 1)

/-- Evaluate the user's polynomial at the scope's public field element. -/
def seedValue (seed : Seed F k) (z : F) : F :=
  (seed.1 : F) + tailValue seed.2 z

omit [Fintype F] [DecidableEq F] in
/-- The split seed representation evaluates the full coefficient vector. -/
theorem seedValue_eq_sum (seed : Seed F k) (z : F) :
    seedValue seed z =
      ∑ i : Fin (k + 1), ((Fin.cons (α := fun _ => Nonzero F) seed.1 seed.2 i) : F) * z ^ i.val := by
  rw [Fin.sum_univ_succ]
  simp [seedValue, tailValue]

/-- The public oracle values at each scope. Zero is a valid evaluation scalar. -/
structure PublicTable (F G Scope : Type*) where
  base : Scope → G
  evaluation : Scope → F

/-- The public table and one user's stable candidate output per scope. -/
structure OutputView (F G Scope : Type*) where
  table : PublicTable F G Scope
  pseudonym : Scope → G

/-- The output map exposes a rejection for an identity base, identity nym, or nym
    equal to the designated nonzero profile base point `bp1`. -/
def accepted (bp1 : G) (table : PublicTable F G Scope) (output : Scope → G)
    (scope : Scope) : Option G :=
  if table.base scope ≠ 0 ∧ output scope ≠ 0 ∧ output scope ≠ bp1
  then some (output scope) else none

omit [Field F] [Fintype F] [DecidableEq F] [Module F G] [Fintype Scope] [DecidableEq Scope] in
/-- The acceptance adapter reports precisely the public rejection events. -/
theorem accepted_eq_none_iff (bp1 : G) (table : PublicTable F G Scope)
    (output : Scope → G) (scope : Scope) :
    accepted bp1 table output scope = none ↔
      table.base scope = 0 ∨ output scope = 0 ∨ output scope = bp1 := by
  simp [accepted, ite_eq_right_iff]
  tauto

/-- List queries read the same public table and observe the same result on repeats. -/
def readAccepted {Octets : Type*} (bp1 : G) (encode : G → Octets)
    (view : OutputView F G Scope) (requests : List Scope) : List (Option Octets) :=
  requests.map fun scope => (accepted bp1 view.table view.pseudonym scope).map encode

/-- Expose the public table and the per-scope encoded result, with rejections visible. -/
def scoreAccepted {Octets : Type*} (bp1 : G) (encode : G → Octets)
    (score : PublicTable F G Scope → (Scope → Option Octets) → ℝ)
    (view : OutputView F G Scope) : ℝ :=
  score view.table fun scope => (accepted bp1 view.table view.pseudonym scope).map encode

/-- The base exponent sampler is carried to the nonidentity points by a bijection. -/
def nonzeroBaseEquiv (g : G) (hg : Function.Bijective fun a : F => a • g) :
    Nonzero F ≃ Nonzero G :=
  (Equiv.ofBijective (fun a : F => a • g) hg).subtypeEquiv fun a => by
    change a ≠ 0 ↔ a • g ≠ 0
    have hz : a • g = 0 ↔ a = 0 := by
      simpa only [zero_smul] using (hg.injective.eq_iff (a := a) (b := 0))
    exact (not_congr hz).symm

private def publicTable (g : G) (evaluation : Scope → F) (bases : Scope → Nonzero F) :
    PublicTable F G Scope :=
  ⟨fun scope => (bases scope : F) • g, evaluation⟩

/-- The candidate output scales the public base by the seed's value at that scope. -/
def realView (g : G) (seed : Seed F k) (evaluation : Scope → F)
    (bases : Scope → Nonzero F) : OutputView F G Scope where
  table := publicTable g evaluation bases
  pseudonym scope := seedValue seed (evaluation scope) • ((bases scope : F) • g)

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
/-- The public row supplies both inputs to the real pseudonym calculation. -/
theorem realView_pseudonym_eq (g : G) (seed : Seed F k) (evaluation : Scope → F)
    (bases : Scope → Nonzero F) (scope : Scope) :
    let view := realView g seed evaluation bases
    view.pseudonym scope = seedValue seed (view.table.evaluation scope) • view.table.base scope :=
  rfl

private def idealView (g : G) (evaluation : Scope → F) (bases : Scope → Nonzero F)
    (outputs : Scope → F) : OutputView F G Scope :=
  ⟨publicTable g evaluation bases, fun scope => outputs scope • g⟩

/-- Uniform nonzero base exponents give a uniform nonidentity public base for every
    scope when scalar multiplication by `g` is bijective. Each evaluation scalar is
    sampled independently from the whole field. -/
def realGame (g : G) (k : ℕ) (score : OutputView F G Scope → ℝ) : ℝ :=
  average (Seed F k) fun seed =>
    average (Scope → F) fun evaluation =>
      average (Scope → Nonzero F) fun bases => score (realView g seed evaluation bases)

/-- The same public table sampling with an independent uniform output per scope. -/
def idealGame (g : G) (score : OutputView F G Scope → ℝ) : ℝ :=
  average (Scope → F) fun evaluation =>
    average (Scope → Nonzero F) fun bases =>
      average (Scope → F) fun outputs => score (idealView g evaluation bases outputs)

private abbrev ScopeCoins (F : Type*) [Zero F] := (F × F) × Nonzero F

private def challengeView (g X Y T : G) (tail : Fin k → Nonzero F)
    (evaluation : Scope → F) (coins : Scope → ScopeCoins F) : OutputView F G Scope :=
  let rawBase scope := (coins scope).1.1 • Y + (coins scope).1.2 • g
  let base scope := if rawBase scope = 0 then ((coins scope).2 : F) • g else rawBase scope
  ⟨⟨base, evaluation⟩, fun scope =>
    let rawOutput := (coins scope).1.1 • T + (coins scope).1.2 • X
    let constant := if rawBase scope = 0 then rawOutput + ((coins scope).2 : F) • X
      else rawOutput
    constant + tailValue tail (evaluation scope) • base scope⟩

/-- Apply the usual two-mask DDH step to the constant term at every scope. The zero
    challenge secret is repaired as in the multi-base reduction. If the two masks
    produce an identity base, replace its exponent with a fresh nonzero coin and
    add the corresponding multiple of the challenge secret to the output. -/
def reduction (g : G) (k : ℕ) (score : OutputView F G Scope → ℝ) (X Y T : G) : ℝ :=
  average (Nonzero F) fun replacement =>
    let X' := if X = 0 then (replacement : F) • g else X
    let T' := if X = 0 then T + (replacement : F) • Y else T
    average (Fin k → Nonzero F) fun tail =>
      average (Scope → F) fun evaluation =>
        average (Scope → ScopeCoins F) fun coins =>
          score (challengeView g X' Y T' tail evaluation coins)

private def repairCoin : (F × Nonzero F) ≃ (F × Nonzero F) := by
  let swap (p : F × Nonzero F) : F × Nonzero F :=
    if ha : p.1 = 0 then p else (p.2, ⟨p.1, ha⟩)
  have hs : Function.Involutive swap := by
    rintro ⟨a, b⟩
    by_cases ha : a = 0
    · simp [swap, ha]
    · simp [swap, ha, b.property]
  exact ⟨swap, swap, hs, hs⟩

omit [Fintype F] in
private theorem repairCoin_snd (p : F × Nonzero F) :
    (repairCoin p).2 = repairedSeed p.1 p.2 := by
  by_cases hp : p.1 = 0 <;> simp [repairCoin, repairedSeed, hp]

private theorem average_repaired_rows (score : (Scope → Nonzero F) → ℝ) :
    average (Scope → F × Nonzero F)
        (fun coins => score fun scope => repairedSeed (coins scope).1 (coins scope).2) =
      average (Scope → Nonzero F) score := by
  let e : (Scope → F × Nonzero F) ≃ (Scope → F × Nonzero F) :=
    Equiv.piCongrRight fun _ => repairCoin
  calc
    _ = average (Scope → F × Nonzero F) (fun coins => score fun scope => (e coins scope).2) :=
      average_congr fun coins => congrArg score (funext fun scope => (repairCoin_snd (coins scope)).symm)
    _ = average (Scope → F × Nonzero F) (fun coins => score fun scope => (coins scope).2) :=
      average_equiv e (fun coins => score fun scope => (coins scope).2)
    _ = _ := by
      rw [average_function_pair]
      simp only [average_const]

private def repairShift (x : F) (tail : Fin k → Nonzero F) (z : F)
    (p : F × Nonzero F) : F :=
  (if p.1 = 0 then (p.2 : F) * x else 0) + tailValue tail z * (repairedSeed p.1 p.2 : F)

omit [Fintype F] [Fintype Scope] [DecidableEq Scope] in
private theorem challengeView_exponents (g : G) (hg : Function.Injective fun a : F => a • g)
    (x y d : F) (tail : Fin k → Nonzero F) (evaluation : Scope → F)
    (coins : Scope → ScopeCoins F) :
    let base scope := (coins scope).1.1 * y + (coins scope).1.2
    let repaired scope := repairedSeed (base scope) (coins scope).2
    let output scope := x * base scope + (coins scope).1.1 * d +
      repairShift x tail (evaluation scope) (base scope, (coins scope).2)
    challengeView g (x • g) (y • g) ((x * y + d) • g) tail evaluation coins =
      idealView g evaluation repaired output := by
  dsimp only
  have hbase (scope : Scope) :
      (coins scope).1.1 • (y • g) + (coins scope).1.2 • g =
        ((coins scope).1.1 * y + (coins scope).1.2) • g := by
    rw [add_smul, mul_smul]
  have houtput (scope : Scope) :
      (coins scope).1.1 • ((x * y + d) • g) + (coins scope).1.2 • (x • g) =
        (x * ((coins scope).1.1 * y + (coins scope).1.2) + (coins scope).1.1 * d) • g := by
    simp only [← mul_smul, ← add_smul]
    congr 1
    ring
  have hzero (a : F) : a • g = 0 ↔ a = 0 := by
    simpa only [zero_smul] using (hg.eq_iff (a := a) (b := 0))
  unfold challengeView idealView publicTable
  simp only [hbase, houtput, hzero]
  congr 2
  · funext scope
    by_cases h : (coins scope).1.1 * y + (coins scope).1.2 = 0 <;> simp [repairedSeed, h]
  · funext scope
    by_cases h : (coins scope).1.1 * y + (coins scope).1.2 = 0 <;>
      simp [repairedSeed, repairShift, h, ← mul_smul, ← add_smul, add_assoc]

private def realScopeCoins (y : F) : ScopeCoins F ≃ (F × Nonzero F) × F where
  toFun p := (((realCoins y p.1).1, p.2), (realCoins y p.1).2)
  invFun p := ((realCoins y).symm (p.1.1, p.2), p.1.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype F] in
private theorem repairShift_real (x : F) (tail : Fin k → Nonzero F) (z : F)
    (a : F) (b : Nonzero F) :
    x * a + repairShift x tail z (a, b) =
      (x + tailValue tail z) * (repairedSeed a b : F) := by
  by_cases h : a = 0 <;> simp [repairShift, repairedSeed, h] <;> ring

private theorem real_coins_law (g : G) (hg : Function.Injective fun a : F => a • g)
    (x : Nonzero F) (y : F) (tail : Fin k → Nonzero F) (evaluation : Scope → F)
    (score : OutputView F G Scope → ℝ) :
    average (Scope → ScopeCoins F) (fun coins =>
      score (challengeView g ((x : F) • g) (y • g)
        (((x : F) * y + 0) • g) tail evaluation coins)) =
    average (Scope → Nonzero F) (fun bases => score (realView g (x, tail) evaluation bases)) := by
  let e : (Scope → ScopeCoins F) ≃ (Scope → (F × Nonzero F) × F) :=
    Equiv.piCongrRight fun _ => realScopeCoins y
  let f (coins : Scope → F × Nonzero F) :=
    score (realView g (x, tail) evaluation fun scope => repairedSeed (coins scope).1 (coins scope).2)
  calc
    _ = average (Scope → ScopeCoins F) (fun coins => f fun scope => (e coins scope).1) := by
      apply average_congr
      intro coins
      rw [challengeView_exponents g hg]
      simp only [f, e, Equiv.piCongrRight_apply, realScopeCoins, realCoins, mul_zero, add_zero,
        repairShift_real, realView, idealView, seedValue, mul_smul, Pi.map_apply]
      rfl
    _ = average (Scope → (F × Nonzero F) × F) (fun coins => f fun scope => (coins scope).1) :=
      average_equiv e (fun coins => f fun scope => (coins scope).1)
    _ = _ := by
      rw [average_function_pair]
      simp only [average_const]
      exact average_repaired_rows (fun bases => score (realView g (x, tail) evaluation bases))

omit [Fintype F] in
private def translateScopeCoins (x : F) (tail : Fin k → Nonzero F) (z : F) :
    ScopeCoins F ≃ (F × Nonzero F) × F where
  toFun p := ((p.1.1, p.2), p.1.2 + repairShift x tail z (p.1.1, p.2))
  invFun p := ((p.1.1, p.2 - repairShift x tail z p.1), p.1.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem random_coins_law (g : G) (hg : Function.Injective fun a : F => a • g)
    (x : Nonzero F) (y d : F) (hd : d ≠ 0) (tail : Fin k → Nonzero F)
    (evaluation : Scope → F) (score : OutputView F G Scope → ℝ) :
    average (Scope → ScopeCoins F) (fun coins =>
      score (challengeView g ((x : F) • g) (y • g)
        (((x : F) * y + d) • g) tail evaluation coins)) =
    average (Scope → Nonzero F) (fun bases =>
      average (Scope → F) fun outputs => score (idealView g evaluation bases outputs)) := by
  let e : (Scope → ScopeCoins F) ≃ (Scope → (F × Nonzero F) × F) :=
    Equiv.piCongrRight fun scope =>
      ((randomCoins (x : F) y d 0 hd).prodCongr (Equiv.refl (Nonzero F))).trans
        (translateScopeCoins x tail (evaluation scope))
  let f (coins : Scope → (F × Nonzero F) × F) :=
    score (idealView g evaluation (fun scope => repairedSeed (coins scope).1.1 (coins scope).1.2)
      (fun scope => (coins scope).2))
  calc
    _ = average (Scope → ScopeCoins F) (fun coins => f (e coins)) := by
      apply average_congr
      intro coins
      rw [challengeView_exponents g hg]
      simp only [f, e, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply,
        Equiv.prodCongr_apply, randomCoins, translateScopeCoins, add_zero]
      rfl
    _ = average (Scope → (F × Nonzero F) × F) f := average_equiv e _
    _ = _ := by
      rw [average_function_pair]
      exact average_repaired_rows (fun bases =>
        average (Scope → F) fun outputs => score (idealView g evaluation bases outputs))

private def realWithHead (g : G) (score : OutputView F G Scope → ℝ)
    (x : Nonzero F) (k : ℕ) : ℝ :=
  average (Fin k → Nonzero F) fun tail =>
    average (Scope → F) fun evaluation =>
      average (Scope → Nonzero F) fun bases => score (realView g (x, tail) evaluation bases)

private theorem reduced_fixed_offset (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (score : OutputView F G Scope → ℝ) (x y d : F) :
    reduction g k score (x • g) (y • g) ((x * y + d) • g) =
      if d = 0 then average (Nonzero F) (fun h => realWithHead g score (repairedSeed x h) k)
      else idealGame g score := by
  have : Nonempty (Nonzero F) := ⟨⟨1, one_ne_zero⟩⟩
  unfold reduction
  simp only
  by_cases hd : d = 0
  · subst d
    rw [ite_eq_left rfl]
    apply average_congr
    intro replacement
    obtain ⟨hX, hT⟩ := adjustChallenge_eq g hg x y 0 replacement
    rw [hX, hT]
    unfold realWithHead
    apply average_congr
    intro tail
    exact average_congr fun evaluation => real_coins_law g hg _ y tail evaluation score
  · rw [ite_eq_right hd, ← average_const (α := Nonzero F) (idealGame g score)]
    apply average_congr
    intro replacement
    obtain ⟨hX, hT⟩ := adjustChallenge_eq g hg x y d replacement
    rw [hX, hT, ← average_const (α := Fin k → Nonzero F) (idealGame g score)]
    apply average_congr
    intro tail
    exact average_congr fun evaluation => random_coins_law g hg _ y d hd tail evaluation score

private theorem reduced_offset_law (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (score : OutputView F G Scope → ℝ) (d : F) :
    (average F fun x => average F fun y =>
      reduction g k score (x • g) (y • g) ((x * y + d) • g)) =
      if d = 0 then realGame g k score else idealGame g score := by
  simp_rw [reduced_fixed_offset g hg k score, average_const]
  by_cases hd : d = 0
  · simp only [ite_eq_left hd]
    rw [realGame, average_prod]
    exact repairedSeed_law (fun x => realWithHead g score x k)
  · simp only [ite_eq_right hd, average_const]

/-- The reduction's real DDH branch has exactly the real polynomial-output law. -/
theorem ddhReal_reduction (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (score : OutputView F G Scope → ℝ) :
    ddhReal F g (reduction g k score) = realGame g k score := by
  simpa [ddhReal] using reduced_offset_law g hg k score (0 : F)

/-- The random DDH branch has the ideal law at each nonzero offset and the real law
    at the zero offset. -/
theorem ddhRandom_reduction (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (score : OutputView F G Scope → ℝ) :
    ddhRandom F g (reduction g k score) =
      (realGame g k score + (Fintype.card (Nonzero F) : ℝ) * idealGame g score) /
        (Fintype.card F : ℝ) :=
  ddhRandom_of_offsets g _ _ _ (reduced_offset_law g hg k score)

/-- Polynomial PM-DDH for the public table and candidate outputs. The factor is the
    nonzero-offset probability of one static challenge and is independent of the
    scope count and coefficient count. -/
theorem pm_ddh (g : G) (hg : Function.Bijective fun a : F => a • g)
    (k : ℕ) (score : OutputView F G Scope → ℝ) :
    |ddhReal F g (reduction g k score) - ddhRandom F g (reduction g k score)| =
      (1 - 1 / (Fintype.card F : ℝ)) * |realGame g k score - idealGame g score| := by
  rw [ddhReal_reduction g hg.injective, ddhRandom_reduction g hg.injective,
    ← nonzeroFraction_eq (F := F)]
  exact scaled_abs_diff (F := F) _ _

/-- The same exact advantage relation holds after applying the public acceptance and
    encoding rules, allowing the score to observe every rejection. -/
theorem pm_ddh_accepted {Octets : Type*} (g : G) (hg : Function.Bijective fun a : F => a • g)
    (k : ℕ) (bp1 : G) (encode : G → Octets)
    (score : PublicTable F G Scope → (Scope → Option Octets) → ℝ) :
    let A := scoreAccepted bp1 encode score
    |ddhReal F g (reduction g k A) - ddhRandom F g (reduction g k A)| =
      (1 - 1 / (Fintype.card F : ℝ)) * |realGame g k A - idealGame g A| :=
  pm_ddh g hg k _

section MultipleUsers

variable {users : ℕ}

/-- A score may jointly inspect all users' outputs under the same public table. -/
abbrev UsersScore (F G Scope : Type*) (users : ℕ) :=
  PublicTable F G Scope → (Fin users → Scope → G) → ℝ

private def userOutputs (g : G) (cut : ℕ) (env : UserEnvironment F Scope k users)
    (table : PublicTable F G Scope) : Fin users → Scope → G :=
  fun u scope => if (u : ℕ) < cut then env.2 u scope • g else
    seedValue (env.1 u) (table.evaluation scope) • table.base scope

/-- Users below `cut` have independent uniform output points per scope and user.
    Other users share the same public table and each evaluate their own seed. -/
def usersGame (g : G) (k cut : ℕ) (score : UsersScore F G Scope users) : ℝ :=
  average (UserEnvironment F Scope k users) fun env =>
    average (Scope → F) fun evaluation =>
      average (Scope → Nonzero F) fun bases =>
        let table := publicTable g evaluation bases
        score table (userOutputs g cut env table)

private def oneUserScore (g : G) (target : Fin users) (env : UserEnvironment F Scope k users)
    (score : UsersScore F G Scope users) (view : OutputView F G Scope) : ℝ :=
  score view.table
    (Function.update (userOutputs g target.val env view.table) target view.pseudonym)

/-- One static challenge switches the target user's whole output row. Every other
    real user evaluates its polynomial on the challenge's public table directly. -/
def usersReduction (g : G) (k : ℕ) (target : Fin users) (score : UsersScore F G Scope users)
    (X Y T : G) : ℝ :=
  average (UserEnvironment F Scope k users) fun env =>
    reduction g k (oneUserScore g target env score) X Y T

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem oneUserScore_real (g : G) (target : Fin users)
    (env : UserEnvironment F Scope k users) (score : UsersScore F G Scope users)
    (seed : Seed F k) (evaluation : Scope → F) (bases : Scope → Nonzero F) :
    oneUserScore g target env score (realView g seed evaluation bases) =
      score (publicTable g evaluation bases)
        (userOutputs g target.val (Function.update env.1 target seed, env.2)
          (publicTable g evaluation bases)) := by
  unfold oneUserScore
  change score (publicTable g evaluation bases) _ = _
  congr 1
  funext u scope
  by_cases hu : u = target
  · subst u
    simp [userOutputs, realView, publicTable]
  · simp only [Function.update_of_ne hu, userOutputs]
    rfl

omit [Fintype F] [DecidableEq F] [DecidableEq G] [Fintype Scope] [DecidableEq Scope] in
private theorem oneUserScore_ideal (g : G) (target : Fin users)
    (env : UserEnvironment F Scope k users) (score : UsersScore F G Scope users)
    (evaluation : Scope → F) (bases : Scope → Nonzero F) (outputRow : Scope → F) :
    oneUserScore g target env score (idealView g evaluation bases outputRow) =
      score (publicTable g evaluation bases)
        (userOutputs g (target.val + 1) (env.1, Function.update env.2 target outputRow)
          (publicTable g evaluation bases)) := by
  unfold oneUserScore
  change score (publicTable g evaluation bases) _ = _
  congr 1
  funext u scope
  by_cases hu : u = target
  · subst u
    simp [userOutputs, idealView]
  · have hn : u.val ≠ target.val := fun h => hu (Fin.ext h)
    have hcut : u.val < target.val + 1 ↔ u.val < target.val := by omega
    simp only [Function.update_of_ne hu, userOutputs, hcut]
    rfl

omit [DecidableEq G] in
private theorem usersGame_real_replacement (g : G) (k : ℕ) (target : Fin users)
    (score : UsersScore F G Scope users) :
    average (UserEnvironment F Scope k users) (fun env => realGame g k (oneUserScore g target env score)) =
      usersGame g k target.val score := by
  let f (env : UserEnvironment F Scope k users) :=
    average (Scope → F) fun evaluation => average (Scope → Nonzero F) fun bases =>
      let table := publicTable g evaluation bases
      score table (userOutputs g target.val env table)
  calc
    _ = average (UserEnvironment F Scope k users) (fun env =>
        average (Seed F k) fun seed => f (Function.update env.1 target seed, env.2)) := by
      simp only [realGame, oneUserScore_real, f]
    _ = _ := average_update_fst target f

omit [DecidableEq G] in
private theorem usersGame_ideal_replacement (g : G) (k : ℕ) (target : Fin users)
    (score : UsersScore F G Scope users) :
    average (UserEnvironment F Scope k users) (fun env => idealGame g (oneUserScore g target env score)) =
      usersGame g k (target.val + 1) score := by
  let f (env : UserEnvironment F Scope k users) (evaluation : Scope → F)
      (bases : Scope → Nonzero F) :=
    let table := publicTable g evaluation bases
    score table (userOutputs g (target.val + 1) env table)
  calc
    _ = average (UserEnvironment F Scope k users) (fun env =>
        average (Scope → F) fun outputRow => average (Scope → F) fun evaluation =>
          average (Scope → Nonzero F) fun bases => f (env.1, Function.update env.2 target outputRow)
            evaluation bases) := by
      apply average_congr
      intro env
      simp only [idealGame, oneUserScore_ideal]
      let h (evaluation : Scope → F) (bases : Scope → Nonzero F) (outputRow : Scope → F) :=
        f (env.1, Function.update env.2 target outputRow) evaluation bases
      change (average _ fun evaluation => average _ fun bases => average _ (h evaluation bases)) = _
      calc
        _ = average (Scope → F) (fun evaluation => average (Scope → F) fun outputRow =>
            average (Scope → Nonzero F) fun bases => h evaluation bases outputRow) :=
          average_congr fun evaluation => average_comm (h evaluation)
        _ = _ := average_comm _
    _ = _ := average_update_snd target (fun env =>
      average (Scope → F) fun evaluation =>
        average (Scope → Nonzero F) fun bases => f env evaluation bases)

/-- The real DDH branch starts the adjacent hybrid at the target user. -/
theorem usersDDHReal (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (target : Fin users) (score : UsersScore F G Scope users) :
    ddhReal F g (usersReduction g k target score) = usersGame g k target.val score := by
  unfold usersReduction
  rw [ddhReal_average]
  simp_rw [ddhReal_reduction g hg]
  exact usersGame_real_replacement g k target score

/-- The nonzero offsets have the next hybrid's law. On a zero offset the law is the
    same as in the real DDH branch. -/
theorem usersDDHRandom (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (target : Fin users) (score : UsersScore F G Scope users) :
    ddhRandom F g (usersReduction g k target score) =
      (usersGame g k target.val score +
        (Fintype.card (Nonzero F) : ℝ) * usersGame g k (target.val + 1) score) /
        (Fintype.card F : ℝ) := by
  unfold usersReduction
  rw [ddhRandom_average]
  simp_rw [ddhRandom_reduction g hg]
  rw [average_affine, usersGame_real_replacement, usersGame_ideal_replacement]

private theorem adjacent_advantage (g : G) (hg : Function.Injective fun a : F => a • g)
    (k : ℕ) (target : Fin users) (score : UsersScore F G Scope users) :
    |ddhReal F g (usersReduction g k target score) -
        ddhRandom F g (usersReduction g k target score)| =
      ((Fintype.card (Nonzero F) : ℝ) / (Fintype.card F : ℝ)) *
        |usersGame g k target.val score - usersGame g k (target.val + 1) score| := by
  rw [usersDDHReal g hg, usersDDHRandom g hg]
  exact scaled_abs_diff (F := F) _ _

/-- The multi-user polynomial hybrid uses one static DDH reduction per user and
    incurs no scope-count factor. The public table stays shared in every hybrid. -/
theorem pm_ddh_users (g : G) (hg : Function.Bijective fun a : F => a • g)
    (k : ℕ) (score : UsersScore F G Scope users) :
    (1 - 1 / (Fintype.card F : ℝ)) * |usersGame g k 0 score - usersGame g k users score| ≤
      ∑ j : Fin users, |ddhReal F g (usersReduction g k j score) -
        ddhRandom F g (usersReduction g k j score)| := by
  rw [← nonzeroFraction_eq (F := F)]
  simp_rw [adjacent_advantage g hg.injective]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun j =>
    |usersGame g k j score - usersGame g k (j + 1) score|]
  apply mul_le_mul_of_nonneg_left (abs_le_adjacent_sum (fun j => usersGame g k j score) users)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- If every target reduction has advantage bounded by `ε`, the sum is at most
    `users * ε`. -/
theorem pm_ddh_users_bound (g : G) (hg : Function.Bijective fun a : F => a • g)
    (k : ℕ) (score : UsersScore F G Scope users) (ε : ℝ)
    (h : ∀ j : Fin users, |ddhReal F g (usersReduction g k j score) -
      ddhRandom F g (usersReduction g k j score)| ≤ ε) :
    (1 - 1 / (Fintype.card F : ℝ)) * |usersGame g k 0 score - usersGame g k users score| ≤
      (users : ℝ) * ε := by
  apply (pm_ddh_users g hg k score).trans
  calc
    _ ≤ ∑ _j : Fin users, ε := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [nsmul_eq_mul]

/-- Expose each user's encoded result with the profile's rejections visible. -/
def scoreUsersAccepted {Octets : Type*} (bp1 : G) (encode : G → Octets)
    (score : PublicTable F G Scope → (Fin users → Scope → Option Octets) → ℝ) :
    UsersScore F G Scope users :=
  fun table outputs => score table fun u scope => (accepted bp1 table (outputs u) scope).map encode

/-- Multi-user unlinkability for public outputs after the profile's rejection checks. -/
theorem pm_ddh_users_accepted {Octets : Type*} (g : G) (hg : Function.Bijective fun a : F => a • g)
    (k : ℕ) (bp1 : G) (encode : G → Octets)
    (score : PublicTable F G Scope → (Fin users → Scope → Option Octets) → ℝ) :
    let A := scoreUsersAccepted bp1 encode score
    (1 - 1 / (Fintype.card F : ℝ)) * |usersGame g k 0 A - usersGame g k users A| ≤
      ∑ j : Fin users, |ddhReal F g (usersReduction g k j A) -
        ddhRandom F g (usersReduction g k j A)| :=
  pm_ddh_users g hg k _

end MultipleUsers

end Polynomial

end

end Pseudonym.UnlinkabilityDDH
