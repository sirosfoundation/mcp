-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryEagerRestrict
import DeviceBinding.AuxiliaryCommonBounds
import DeviceBinding.AuxiliaryXmdFirstBlock

/-! # BBS first-block seeds

The registered BBS challenge is `bbsScalarView (toFieldWord (fixedExpand table
payload bbsDST))`. Under `sha outside w` all three of its lookups are read
from the fixed `outside` table. This module adds a separate uniform table
`s` of BBS round-one blocks, indexed by the `b0` digest, exactly as the link
and PA first blocks are indexed. Nothing in `World` or `sha` changes: the
seeds enter through `bbsOutside outside s := joinFirst outside bbsTag s`.

The joint private family over `World × SeedTable` is one eager table. Read
at a fixed seed table it has the law of `signedOutputs (bbsOutside outside s)`.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer Rewinding

set_option exponentiation.threshold 512

/-- The registered BBS hash-to-scalar DST (`mixedScalarDST 0`). -/
def bbsTag : ByteArray := mixedScalarDST 0

theorem bbsTag_public : bbsTag ∈ publicXmdTags :=
  List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)

/-- The outside table with BBS round-one blocks read from the seed table. -/
def bbsOutside (outside : ByteArray → BindingDigest) (s : SeedTable) : ByteArray → BindingDigest :=
  joinFirst outside bbsTag s

private theorem first_disjoint (d₁ d₂ : ByteArray) (sizes : d₁.size ≠ d₂.size) (k : ByteArray)
    (a b : BindingDigest) (ha : readFirst d₁ k = some a) (hb : readFirst d₂ k = some b) : False := by
  have eq := ((readFirst_spec _ k a).mp ha).symm.trans ((readFirst_spec _ k b).mp hb)
  have size := congrArg ByteArray.size eq
  simp only [blockKey_size] at size
  exact sizes (Nat.add_left_cancel size)

private theorem commute_first (outside : ByteArray → BindingDigest) (d₁ d₂ : ByteArray)
    (sizes : d₁.size ≠ d₂.size) (a b : SeedTable) :
    joinFirst (joinFirst outside d₁ a) d₂ b = joinFirst (joinFirst outside d₂ b) d₁ a := by
  funext k
  cases h₁ : readFirst d₁ k with
  | none => simp [joinFirst, h₁]
  | some x =>
    cases h₂ : readFirst d₂ k with
    | none => simp [joinFirst, h₁, h₂]
    | some y => exact (first_disjoint d₁ d₂ sizes k x y h₁ h₂).elim

private theorem commute_joined {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (dst : ByteArray)
    (tag : dst ∈ publicXmdTags) (outside : ByteArray → BindingDigest) (b : Blocks limbs reps) (s : SeedTable) :
    joined (joinFirst outside dst s) b = joinFirst (joined outside b) dst s := by
  funext k
  cases tr : readTransfer limbs reps k with
  | none => simp [joined, joinFirst, tr]
  | some site =>
    obtain ⟨d, j, t⟩ := site
    cases block : readFirst dst k with
    | none => simp [joined, joinFirst, tr, block]
    | some e =>
      exact (transfer_not_xmd_block d j t e.val 1 _ tag
        (((readTransfer_spec fits k d j t).mp tr).symm.trans ((readFirst_spec _ k e).mp block))).elim

/-- The registered table with BBS seeds is the registered table with its
BBS round-one blocks replaced. -/
theorem sha_bbsOutside {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps) :
    sha (bbsOutside outside s) w = joinFirst (sha outside w) bbsTag s := by
  unfold sha bbsOutside
  rw [commute_first outside bbsTag (deviceFieldDST 1) (by decide) s w.2.1,
    commute_first _ bbsTag (deviceFieldDST 2) (by decide) s w.2.2,
    commute_joined fits bbsTag bbsTag_public]

/-- One private tape for every public table and every BBS seed table. -/
noncomputable def jointOutputs {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog) :
    ProbComp (World limbs reps × SeedTable → A × SigningLog) :=
  fixedTape.eagerTable fun ws => simulateQ (Signing.Table.fixed (sha (bbsOutside outside ws.2) ws.1))
    (lowerRaw (compileMarked secret shake P log))

/-- At a fixed seed table the joint family has the registered family law. -/
theorem jointOutputs_at {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (s : SeedTable) :
    (fun G w => G (w, s)) <$> jointOutputs (limbs := limbs) (reps := reps) outside secret shake P log =ᵈ
      signedOutputs (bbsOutside outside s) secret shake P log :=
  EagerRestrict.eagerTable_comp _ (fun w : World limbs reps => (w, s))

theorem jointOutputs_at_support {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (G : World limbs reps × SeedTable → A × SigningLog)
    (hG : G ∈ support (jointOutputs outside secret shake P log)) (s : SeedTable) :
    (fun w => G (w, s)) ∈ support (signedOutputs (bbsOutside outside s) secret shake P log) := by
  have law := support_eq_of_evalDistEq (jointOutputs_at (limbs := limbs) (reps := reps) outside secret shake P log s)
  rw [support_map] at law
  exact law ▸ Set.mem_image_of_mem _ hG

/-- One deterministic raw client realizes the joint family on every world and seed table. -/
theorem joint_private_tape {limbs reps q : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (G : World limbs reps × SeedTable → A × SigningLog)
    (hG : G ∈ support (jointOutputs outside secret shake P log)) :
    ∃ client : OracleComp RawSHA (A × SigningLog), IsQueryBoundP client (fun _ => True) q ∧
      ∀ w s, run client (sha (bbsOutside outside s) w) = G (w, s) := by
  let program := lowerRaw (compileMarked secret shake P log)
  obtain ⟨tape, law⟩ := eagerTable_fixedEnvironment
    (fun ws : World limbs reps × SeedTable => simulateQ (Signing.Table.fixed (sha (bbsOutside outside ws.2) ws.1)) program) G hG
  let state : TapeState := (tape, fixedTape.begin)
  exact ⟨onTape program state, onTape_budget program state q (compileRaw_sha_budget _ _ _ _ q budget),
    fun w s => (onTape_exact program _ state).trans (law (w, s))⟩

/-- The ceiling of `2^384 / r` for the BLS12-381 scalar order `r`. -/
def bbsFiberBound : Nat := (2^384 - 1) / bbsScalarOrder + 1

/-- With the second block any function of the first, a BLS scalar value has
at most `bbsFiberBound` first blocks. -/
theorem first_bbs_fiber (second : BindingDigest → BindingDigest) (target : Nat) :
    (Finset.univ.filter fun w => bbsScalarView (toFieldWord (output w (second w))) = target).card ≤
      bbsFiberBound := by
  classical
  let value := fun w => toFieldWord (output w (second w))
  let quotient := fun (w : BindingDigest) => (⟨(value w).val / bbsScalarOrder, by
    have le : (value w).val ≤ 2^384-1 := Nat.le_pred_of_lt (value w).isLt
    exact Nat.lt_succ_of_le (Nat.div_le_div_right le)⟩ : Fin bbsFiberBound)
  rw [← show (Finset.univ : Finset (Fin bbsFiberBound)).card = bbsFiberBound by simp]
  apply Finset.card_le_card_of_injOn quotient (fun _ _ => Finset.mem_univ _)
  intro w hw v hv eq
  have rem := (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm
  change (value w).val % bbsScalarOrder = (value v).val % bbsScalarOrder at rem
  have quo := congrArg Fin.val eq
  change (value w).val / bbsScalarOrder = (value v).val / bbsScalarOrder at quo
  have whole : value w = value v := by
    apply Fin.ext
    calc
      _ = (value w).val % bbsScalarOrder + bbsScalarOrder * ((value w).val / bbsScalarOrder) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [rem, quo]
      _ = _ := Nat.mod_add_div _ _
  have both := toFieldWord.injective whole
  exact congrArg Prod.fst both

theorem bbsFiberBound_le : bbsFiberBound ≤ 3 * 2^128 := by decide

/-- The BLS scalar challenge read with first block `w` at seed `k`. -/
def bbsProject (outside : ByteArray → BindingDigest) (k w : BindingDigest) : Nat :=
  bbsScalarView (toFieldWord (output w (outside (blockKey (k.val ^^^ w.val) 2 bbsTag))))

private theorem route_exact {A : Type} (P : OracleComp RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (words : SeedTable) :
    run (simulateQ (routeFirst outside dst) P) words = run P (joinFirst outside dst words) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query]
    unfold routeFirst joinFirst
    split <;> simp <;> exact ih _

private theorem route_budget {A : Type} (P : OracleComp RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (routeFirst outside dst) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind key next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query, routeFirst]
    split
    · simp only [pure_bind]
      exact (ih _ _ (budget.2 _)).mono (by simp)
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨budget.1, fun w => ih w _ (budget.2 _)⟩

private theorem score_read {A : Type} (P : OracleComp SeedOracle A) (pick : A → BindingDigest)
    (words : SeedTable) : pick (run P words) ∈ visitSet
      (P >>= fun a => SeedOracle.query (pick a)) words := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact Finset.mem_insert_self ..
  | query_bind d next ih =>
    rw [bind_assoc]
    exact Finset.mem_insert_of_mem (ih (words d))

/-- Original BBS seed tables that score but have at most `h` usable
replacement first blocks. A usable block scores, returns to the same `b0`
seed and changes the BLS scalar challenge. -/
noncomputable def bbsRare {A : Type} (outside : ByteArray → BindingDigest) (F : SeedTable → A)
    (score : A → Bool) (msg : A → ByteArray) (h : Nat) : Finset SeedTable :=
  let acc := Finset.univ.filter fun b => score (F b) = true
  let pick := fun b => outside (b0Key (msg (F b)) bbsTag)
  acc.filter fun c => (usable acc pick (fun x w => bbsProject outside (pick x) w ≠
    bbsProject outside (pick x) (x (pick x))) c).card ≤ h

/-- At most `(q+1)·(bbsFiberBound+h)/2^256` of the BBS seed tables are rare
for a raw client with `q` SHA calls. -/
theorem bbs_raw_few_partners {A : Type} (P : OracleComp RawSHA A)
    (outside : ByteArray → BindingDigest) (score : A → Bool) (msg : A → ByteArray) (q h : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    Fintype.card BindingDigest *
        (bbsRare outside (fun b => run P (joinFirst outside bbsTag b)) score msg h).card ≤
      Fintype.card SeedTable * (q+1) * (bbsFiberBound+h) := by
  classical
  let out := fun b : SeedTable => run P (joinFirst outside bbsTag b)
  let acc := Finset.univ.filter fun b => score (out b) = true
  let pick := fun b => outside (b0Key (msg (out b)) bbsTag)
  let client := simulateQ (routeFirst outside bbsTag) P
  let key := fun a => outside (b0Key (msg a) bbsTag)
  let witness := client >>= fun a => SeedOracle.query (key a)
  have spent : IsQueryBoundP witness (fun _ => True) (q+1) :=
    isQueryBoundP_bind (route_budget P outside bbsTag q budget) fun a _ => by
      rw [isQueryBoundP_iff_isChargeBound]
      change PFunctor.FreeM.IsChargeBound (liftM (SeedOracle.query (key a))) _ 1
      rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
      decide
  have reached (b : SeedTable) (_ : b ∈ acc) : pick b ∈ visitSet witness b := by
    change key (run P (joinFirst outside bbsTag b)) ∈ visitSet witness b
    rw [← route_exact P outside bbsTag b]
    exact score_read client key b
  exact projected_auxiliary_centers witness (q+1) spent 0 acc pick reached
    (fun c w => bbsProject outside (pick c) w) bbsFiberBound h
    (fun c _ => first_bbs_fiber (fun w => outside (blockKey ((pick c).val ^^^ w.val) 2 bbsTag)) _)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
