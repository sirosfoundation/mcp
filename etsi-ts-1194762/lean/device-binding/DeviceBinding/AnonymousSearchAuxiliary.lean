-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousBbsSignedSearch
import DeviceBinding.AuxiliaryBbsSearch
import DeviceBinding.AnonymousPrefixBudget

/-! Transfer, link and separate-PA searches around one original on the
indexed digest-sensitive response environment. Each signing query first reads
its actual message digest from the very same virtual SHA table. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {A R : Type} {limbs reps bits honest : Nat}

/-- The public SHA is still open. The signing environment is indexed by the
ordinal, honest handle, exact signed bytes and digest returned on those bytes. -/
def signedRaw (reply : DigestReplies honest) (P : OracleComp (MultiUser.Ports honest) A)
    (tape : TapeState) (ordinal : Nat) : OracleComp RawSHA A :=
  OracleComp.recOn (motive := fun _ => TapeState → Nat → OracleComp RawSHA A) P
    (fun a _ _ => pure a)
    (fun u _ next st i => match u with
      | .inl (.inl n) => let z := deterministicTape n st; next z.1 z.2 i
      | .inl (.inr (key,msg)) => RawSHA.query msg >>= fun h => next (reply i key msg h) st (i+1)
      | .inr msg => RawSHA.query msg >>= fun h => next h st i) tape ordinal

theorem signedRaw_budget (reply : DigestReplies honest) (P : OracleComp (MultiUser.Ports honest) A)
    (tape : TapeState) (ordinal q : Nat) (budget : IsQueryBoundP P (fun t => signedSeedCost t = true) q) :
    IsQueryBoundP (signedRaw reply P tape ordinal) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing tape ordinal q with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind u cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    rcases u with (n|⟨k,msg⟩)|msg
    · exact ih _ _ _ _ (by simpa only [show signedSeedCost (honest := honest) (.inl (.inl n)) = false from rfl,
        Bool.false_eq_true, ite_false, Nat.sub_zero] using budget.2 _)
    · apply (isQueryBoundP_query_bind_iff _ _ _ _).mpr
      exact ⟨Or.inr (budget.1.resolve_left (by simp [signedSeedCost])), fun _ => ih _ _ _ _ (budget.2 _)⟩
    · apply (isQueryBoundP_query_bind_iff _ _ _ _).mpr
      exact ⟨Or.inr (budget.1.resolve_left (by simp [signedSeedCost])), fun _ => ih _ _ _ _ (budget.2 _)⟩

/-- All BBS seed slices of this same raw program are the registered BBS
program; the signing reply always uses the digest from the chosen slice. -/
theorem signedRaw_seed (outside : ByteArray → BindingDigest) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat) :
    simulateQ (routeFirst outside bbsTag) (signedRaw reply P tape ordinal) =
      signedSeedProgram outside reply P tape ordinal := by
  induction P using OracleComp.inductionOn generalizing tape ordinal with
  | pure _ => rfl
  | query_bind u cont ih =>
    rcases u with (n|⟨k,msg⟩)|msg
    · exact ih _ _ _
    · change simulateQ _ ((RawSHA.query msg : OracleComp RawSHA _) >>= _) = routeFirst outside bbsTag msg >>= _
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun _ => ih _ _ _
    · change simulateQ _ ((RawSHA.query msg : OracleComp RawSHA _) >>= _) = routeFirst outside bbsTag msg >>= _
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun _ => ih _ _ _

noncomputable def transferScarcity (reps bits q ht : Nat) : ENNReal :=
  (((q+1)*((2^(256-bits))^reps+ht) : Nat) : ENNReal) / (Fintype.card (TransferBlock reps) : Nat)

noncomputable def fieldScarcity (q hx : Nat) : ENNReal :=
  (((q+1)*(fieldFiberBound+hx) : Nat) : ENNReal) / (Fintype.card BindingDigest : Nat)

private theorem prob_count {W : Type} [Fintype W] [SampleableType W] (S : Finset W)
    (n b : Nat) (pos : 0 < n) (count : n*S.card ≤ Fintype.card W*b) :
    Pr{let w ← $ᵗ W}[w ∈ S] ≤ (b : ENNReal) / n := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hw : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast pos
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ hw hn).mpr
  exact_mod_cast (show S.card*n ≤ b*Fintype.card W by simpa only [Nat.mul_comm] using count)

private theorem rawWorld_rare [Fintype R] (rounds : R → SMRound) (fits : bits ≤ 256)
    (indexFits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (q ht hx : Nat) (budget : IsQueryBoundP P (fun _ => True) q) (score : A → Bool) (root : A → BindingDigest) :
    let F (w : World limbs reps) := AuxiliaryTransfer.run P (sha outside w)
    Pr{let w ← $ᵗ (World limbs reps)}[w ∈ rareWorlds fits outside rounds F score root ht hx] ≤
      limbs * transferScarcity reps bits q ht + (1+Fintype.card R : Nat) * fieldScarcity q hx := by
  classical
  intro F
  let TR := fun (w : World limbs reps) (j : Fin limbs) => w.1 ∈ transferRare fits F score root w.2.1 w.2.2 j ht
  let LI := fun (w : World limbs reps) => w.2.1 ∈ linkRare outside F score root w.1 w.2.2 hx
  let PA := fun (w : World limbs reps) (i : R) => w.2.2 ∈ paRare outside F score root w.1 w.2.1 (rounds i) hx
  have tr (j : Fin limbs) : Pr{let w ← $ᵗ (World limbs reps)}[TR w j] ≤ transferScarcity reps bits q ht := by
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_snd
    rintro ⟨l,p⟩
    let rem := joinFirst (joinFirst outside (deviceFieldDST 1) l) (deviceFieldDST 2) p
    have same (b) : AuxiliaryTransfer.run P (AuxiliaryTransfer.joined rem b) = F (b,l,p) := rfl
    change Pr{let b ← $ᵗ (AuxiliaryTransfer.Blocks limbs reps)}[b ∈ transferRare fits F score root l p j ht] ≤ _
    unfold transferScarcity
    apply prob_count _ _ _ Fintype.card_pos
    have bound := AuxiliaryTransfer.raw_few_partners (reps := reps) fits rem P score (fun a => (root a,j)) ht budget
    simpa only [transferRare, same, Nat.mul_assoc] using bound
  have li : Pr{let w ← $ᵗ (World limbs reps)}[LI w] ≤ fieldScarcity q hx := by
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    intro b
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_snd
    intro p
    let rem := AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 2) p) b
    have same (l) : AuxiliaryTransfer.run P (joinFirst rem (deviceFieldDST 1) l) = F (b,l,p) := by
      rw [← at_link indexFits outside (b,l,p)]
    change Pr{let l ← $ᵗ SeedTable}[l ∈ linkRare outside F score root b p hx] ≤ _
    unfold fieldScarcity
    apply prob_count _ _ _ Fintype.card_pos
    have bound := AuxiliaryXmd.raw_few_partners P rem (deviceFieldDST 1) score (fun a => roleInput none (root a)) q hx budget
    simpa only [linkRare, rareTables, same, Nat.mul_assoc] using bound
  have pa (i : R) : Pr{let w ← $ᵗ (World limbs reps)}[PA w i] ≤ fieldScarcity q hx := by
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    intro b
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    intro l
    let rem := AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 1) l) b
    have same (p) : AuxiliaryTransfer.run P (joinFirst rem (deviceFieldDST 2) p) = F (b,l,p) := by
      rw [← at_pa indexFits outside (b,l,p)]
    change Pr{let p ← $ᵗ SeedTable}[p ∈ paRare outside F score root b l (rounds i) hx] ≤ _
    unfold fieldScarcity
    apply prob_count _ _ _ Fintype.card_pos
    have bound := AuxiliaryXmd.raw_few_partners P rem (deviceFieldDST 2) score (fun a => roleInput (some (rounds i)) (root a)) q hx budget
    simpa only [paRare, rareTables, same, Nat.mul_assoc] using bound
  have classify (w : World limbs reps) : w ∈ rareWorlds fits outside rounds F score root ht hx ↔
      (∃ j, TR w j) ∨ LI w ∨ ∃ i, PA w i := by
    simp [rareWorlds, TR, LI, PA]
  apply le_trans (prEvent_mono _ _ _ (fun w h => (classify w).mp h))
  apply (prEvent_or_le _ _ _).trans
  apply add_le_add
  · simpa only [Fintype.card_fin] using prEvent_exists_le_card_mul _ _ tr
  · refine (prEvent_or_le _ _ _).trans ((add_le_add li (prEvent_exists_le_card_mul _ _ pa)).trans_eq ?_)
    push_cast
    ring

noncomputable def deviceSearchAllowance (limbs reps bits q roles ht hx T U : Nat) : ENNReal :=
  limbs * transferScarcity reps bits q ht + (1+roles : Nat) * fieldScarcity q hx +
    trialAllowance limbs reps roles ht hx T U

private theorem rawWorld_miss [Fintype R] (rounds : R → SMRound) (fits : bits ≤ 256)
    (indexFits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (q ht hx T U : Nat) (budget : IsQueryBoundP P (fun _ => True) q) (score : A → Bool) (root : A → BindingDigest) :
    let F (w : World limbs reps) := AuxiliaryTransfer.run P (sha outside w)
    Pr{let z ← (do let w ← $ᵗ (World limbs reps)
                   Prod.mk w <$> ($ᵗ (SearchCoins reps T U)))}[
      score (F z.1) = true ∧ searchMiss fits outside rounds F score root z.1 z.2] ≤
      deviceSearchAllowance limbs reps bits q (Fintype.card R) ht hx T U := by
  intro F
  let rare := rareWorlds fits outside rounds F score root ht hx
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (· ∈ rare) _ ?_).trans
    (add_le_add (rawWorld_rare rounds fits indexFits outside P q ht hx budget score root) le_rfl)
  intro w _ regular
  rw [prEvent_map]
  by_cases ok : score (F w) = true
  · simpa only [ok, true_and, trialAllowance] using
      regular_search_miss fits outside rounds F score root w ht hx T U ok regular
  · simp [ok]

/-- Every returned sibling includes its actual word and the output of the
same indexed program at the corresponding table. An optional role is link
or one of the designated separate-PA rounds. -/
structure Partners (A R : Type) (limbs reps : Nat) where
  center : A
  transfer : Fin limbs → Option (TransferBlock reps × A)
  field : Option R → Option (BindingDigest × A)
  bbs : Option (BindingDigest × A)

def Partners.deviceMiss (z : Partners A R limbs reps) : Prop :=
  (∃ j, z.transfer j = none) ∨ ∃ i, z.field i = none

def Partners.miss (z : Partners A R limbs reps) : Prop := z.deviceMiss ∨ z.bbs = none

def worldFamily (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A) (s : SeedTable)
    (w : World limbs reps) : A := AuxiliaryTransfer.run P (sha (bbsOutside outside s) w)

/-- Return the first usable word for each role and its replay, all rooted
at the same center, with current challenge derivations on the changed tables. -/
def partnersAt (rounds : R → SMRound) (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
    (s : SeedTable) (w : World limbs reps) {T U V : Nat} (xs : SearchCoins reps T U)
    (ys : Fin V → BindingDigest) : Partners A R limbs reps :=
  let rem := bbsOutside outside s
  let family := worldFamily outside P s
  let center := family w
  let d := root center
  let rb := sha outside w
  let seed := fun a => rb (b0Key (payload a) bbsTag)
  let bbsFamily := fun t => worldFamily outside P t w
  { center := center
    transfer := fun j => (firstPassing (transferTest fits family score root w j) xs.1).map fun v =>
      (v,family (Function.update w.1 (d,j) v,w.2))
    field := fun idx =>
      let r := idx.map rounds
      let k := (roleRemainder rem w r) (b0Key (roleInput r d) (roleDST r))
      (firstPassing (fieldTest rem rounds family score root w idx) xs.2).map fun v =>
        (v,family (fillRole w r (Function.update (roleTable w r) k v)))
    bbs := (firstPassing (partnerTest bbsFamily score seed (bbsProject rb) s) ys).map fun v =>
      (v,bbsFamily (Function.update s (seed center) v)) }

theorem partnersAt_deviceMiss (rounds : R → SMRound) (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
    (s : SeedTable) (w : World limbs reps) {T U V : Nat} (xs : SearchCoins reps T U)
    (ys : Fin V → BindingDigest) :
    (partnersAt rounds fits outside P score root payload s w xs ys).deviceMiss ↔
      searchMiss fits (bbsOutside outside s) rounds (worldFamily outside P s) score root w xs := by
  simp only [Partners.deviceMiss, partnersAt, searchMiss, Option.map_eq_none_iff]

noncomputable def drawSeeds : ProbComp SeedTable :=
  @uniformSample SeedTable (@instSampleableTypePiFintype BindingDigest inferInstance BindingDigest inferInstance)

private theorem rawFirst (P : OracleComp RawSHA A) (outside : ByteArray → BindingDigest)
    (dst : ByteArray) (s : SeedTable) :
    runAt (simulateQ (routeFirst outside dst) P) s = AuxiliaryTransfer.run P (joinFirst outside dst s) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key cont ih =>
    simp only [runAt, AuxiliaryTransfer.run, simulateQ_bind, simulateQ_spec_query]
    unfold routeFirst joinFirst
    split <;> simp <;> exact ih _

private theorem rawBbs_miss (indexFits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (P : OracleComp RawSHA A) (score : A → Bool) (payload : A → ByteArray) (w : World limbs reps)
    (q h V : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    let rem := sha outside w
    let seed := fun a => rem (b0Key (payload a) bbsTag)
    let F := fun s => worldFamily outside P s w
    Pr{let z ← (do let s ← drawSeeds
                   (fun ys => (s, firstPassing (partnerTest F score seed (bbsProject rem) s) ys)) <$>
                     ($ᵗ (Fin V → BindingDigest)))}[score (F z.1) = true ∧ z.2 = none] ≤ bbsAllowance q h V := by
  intro rem seed F
  let prog := simulateQ (routeFirst rem bbsTag) P
  have rank : IsQueryBoundP prog (fun _ => True) q := by
    apply budget.simulateQ_of_step
    · intro k _
      unfold routeFirst
      split
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · intro k no
      exact (no trivial).elim
  have same : runAt prog = F := by
    funext s
    rw [show prog = _ from rfl, rawFirst]
    exact congrArg (AuxiliaryTransfer.run P) (sha_bbsOutside indexFits outside s w).symm
  have one := attempt_miss prog score seed (bbsProject rem) 0 q bbsFiberBound h V rank
    (fun k v => first_bbs_fiber _ _)
  unfold attempt at one
  rw [same] at one
  exact one

/-- BBS, transfer, link and every designated PA replay have one original
and one common indexed response environment. Candidate vectors for distinct
roles are allowed to be shared as in the actual finite search. -/
noncomputable def commonPartners (rounds : R → SMRound) (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
    (T U V : Nat) : ProbComp (Partners A R limbs reps) := do
  let s ← drawSeeds
  let w ← $ᵗ (World limbs reps)
  let xs ← $ᵗ (SearchCoins reps T U)
  let ys ← $ᵗ (Fin V → BindingDigest)
  pure (partnersAt rounds fits outside P score root payload s w xs ys)

/-- Union loss of the actual first-passing words on the inspected original.
No independence between successful roles, accepted bytes, or indexed signing
requests is required. The table coordinates and proposed words are sampled. -/
theorem commonPartners_miss [Fintype R] (rounds : R → SMRound) (fits : bits ≤ 256)
    (indexFits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
    (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
    (q ht hx hb T U V : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    Pr{let z ← commonPartners (limbs := limbs) (reps := reps) rounds fits outside P score root payload T U V}[
      score z.center = true ∧ z.miss] ≤ deviceSearchAllowance limbs reps bits q (Fintype.card R) ht hx T U + bbsAllowance q hb V := by
  let exp := commonPartners (limbs := limbs) (reps := reps) rounds fits outside P score root payload T U V
  let dev := fun z : Partners A R limbs reps => score z.center = true ∧ z.deviceMiss
  let bbs := fun z : Partners A R limbs reps => score z.center = true ∧ z.bbs = none
  refine (prEvent_mono exp _ (fun z => dev z ∨ bbs z) (fun z h => h.2.elim
    (fun miss => Or.inl ⟨h.1,miss⟩) (fun miss => Or.inr ⟨h.1,miss⟩))).trans ((prEvent_or_le exp dev bbs).trans ?_)
  apply add_le_add
  · unfold exp commonPartners
    apply prEvent_bind_le_of_forall_le
    intro s
    let draw := do
      let w ← $ᵗ (World limbs reps)
      Prod.mk w <$> ($ᵗ (SearchCoins reps T U))
    let pred := fun z : World limbs reps × SearchCoins reps T U =>
      score (worldFamily outside P s z.1) = true ∧
        searchMiss fits (bbsOutside outside s) rounds (worldFamily outside P s) score root z.1 z.2
    have reduce : (dev <$> (do let w ← $ᵗ (World limbs reps)
                               let xs ← $ᵗ (SearchCoins reps T U)
                               let ys ← $ᵗ (Fin V → BindingDigest)
                               pure (partnersAt rounds fits outside P score root payload s w xs ys))) =ᵈ pred <$> draw := by
      simp only [draw, map_bind, map_pure, Functor.map_map]
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro w _
      rw [map_eq_bind_pure_comp]
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro xs _
      simp only [dev, partnersAt_deviceMiss]
      exact OracleComp.EvalDistEq.bind_const ($ᵗ (Fin V → BindingDigest)) (pure (pred (w,xs)) : ProbComp Prop)
    have same := reduce.prEvent_eq id
    simp only [prEvent_map, id_eq] at same
    exact same.trans_le (rawWorld_miss rounds fits indexFits (bbsOutside outside s) P q ht hx T U budget score root)
  · unfold exp commonPartners
    have swap := OracleComp.EvalDistEq.bind_bind_swap drawSeeds ($ᵗ (World limbs reps)) (fun s w => do
      let xs ← $ᵗ (SearchCoins reps T U)
      let ys ← $ᵗ (Fin V → BindingDigest)
      pure (partnersAt rounds fits outside P score root payload s w xs ys))
    rw [swap.prEvent_eq bbs]
    apply prEvent_bind_le_of_forall_le
    intro w
    let F := fun s => worldFamily outside P s w
    let rem := sha outside w
    let seed := fun a => rem (b0Key (payload a) bbsTag)
    let draw := do
      let s ← drawSeeds
      (fun ys => (s,firstPassing (partnerTest F score seed (bbsProject rem) s) ys)) <$>
        ($ᵗ (Fin V → BindingDigest))
    let pred := fun z : SeedTable × Option BindingDigest => score (F z.1) = true ∧ z.2 = none
    have reduce : (bbs <$> (do let s ← drawSeeds
                               let xs ← $ᵗ (SearchCoins reps T U)
                               let ys ← $ᵗ (Fin V → BindingDigest)
                               pure (partnersAt rounds fits outside P score root payload s w xs ys))) =ᵈ pred <$> draw := by
      simp only [draw, map_bind, map_pure, Functor.map_map]
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro s _
      rw [map_eq_bind_pure_comp]
      simp only [bbs, partnersAt, Option.map_eq_none_iff]
      exact OracleComp.EvalDistEq.bind_const _ _
    have same := reduce.prEvent_eq id
    simp only [prEvent_map, id_eq] at same
    exact same.trans_le (rawBbs_miss indexFits outside P score payload w q hb V budget)

/-- Pinned SHA reads are supplied from the concrete transcript before the
unseen table. This also applies to the SHA read made on a signing request. -/
def recordedSignedRaw (reads : List PrefixHashRead) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat) : OracleComp RawSHA A :=
  withPrefix (fun msg => PrefixHashRead.shaAt msg reads) (signedRaw reply P tape ordinal)

theorem recordedSignedRaw_exact (reads : List PrefixHashRead) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat)
    (virtual : ByteArray → BindingDigest) :
    runAt (recordedSignedRaw reads reply P tape ordinal) virtual =
      runAt (signedRaw reply P tape ordinal) (fun msg => (PrefixHashRead.shaAt msg reads).getD (virtual msg)) :=
  withPrefix_run _ _ _

/-- All four kinds of first-passing partner use the retained original.
The rate is uniform in the prior reads, tape and digest-indexed replies.
The profile selects zero or 128 separate-PA searches. -/
theorem indexedPartners_miss (profile : Profile) (fits : bits ≤ 256) (indexFits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (reads : List PrefixHashRead) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat)
    (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
    (q ht hx hb T U V : Nat) (budget : IsQueryBoundP P (fun t => signedSeedCost t = true) q) :
    let raw := recordedSignedRaw reads reply P tape ordinal
    Pr{let z ← commonPartners (limbs := limbs) (reps := reps) (scheduledRound profile) fits outside raw score root payload T U V}[
      score z.center = true ∧ z.miss] ≤
      deviceSearchAllowance limbs reps bits q (match profile with | .sharedBit => 0 | .separatePA => 128) ht hx T U +
        bbsAllowance q hb V := by
  intro raw
  have bound := commonPartners_miss (scheduledRound profile) fits indexFits outside raw score root payload q ht hx hb T U V
    (withPrefix_budget _ _ _ (signedRaw_budget reply P tape ordinal q budget))
  cases profile <;> simpa only [scheduledCard] using bound

end DeviceBinding.AnonymousEnrollment.Search
