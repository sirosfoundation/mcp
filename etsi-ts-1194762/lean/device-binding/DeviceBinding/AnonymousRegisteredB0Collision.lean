-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalRegisteredMixture
import DeviceBinding.AnonymousRegisteredPrefixScanCost
import DeviceBinding.SharedShaAuthenticationRepresentativeCoverage

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork ENNReal Signing.ReplayAuxiliary
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {A : Type} {L limbs N S T U V honest : Nat}
local notation "Ix" => PhaseIndex limbs S T U V

private abbrev FieldTag (U : Nat) := BindingDigest × Option SMRound × Fin U

private def fieldTag : Ix → Option (FieldTag U)
  | .inr (.inr (.inr (.inl tag))) => some tag
  | _ => none

private theorem length_filterMap_zip_le (tags : List Ix) (rows : List A) (f : FieldTag U → A → Option (ByteArray × ByteArray)) :
    ((tags.zip rows).filterMap (fun x => (fieldTag x.1).bind (fun t => f t x.2))).length ≤
      (tags.filterMap fieldTag).length := by
  induction tags generalizing rows with
  | nil => simp
  | cons j js ih =>
    cases rows with
    | nil => simp
    | cons row rest =>
      cases h : fieldTag j with
      | none => simpa [List.filterMap_cons, h] using ih rest
      | some t =>
        cases h' : f t row with
        | none =>
          simp only [List.zip_cons_cons, List.filterMap_cons, h, h', Option.bind_some, List.length_cons]
          exact Nat.le_succ_of_le (ih rest)
        | some z =>
          simpa [List.filterMap_cons, h, h'] using Nat.succ_le_succ (ih rest)

private theorem fieldTag_count (p : Profile) (c : Center) :
    ((choices p S T U V c : List Ix).filterMap fieldTag).length =
      (fieldRounds p).length * U := by
  simp [choices, fieldTag, List.filterMap_flatMap, List.filterMap_map, List.length_flatMap, List.sum_replicate,
    Function.comp_def, Nat.mul_comm]

variable (base : BbsEphRequest limbs N L)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

private def fieldB0Pair (a : Obs) (tag : FieldTag U) (row : Row) : Option (ByteArray × ByteArray) :=
  row.1.parsed.map fun b => (b0Key (roleInput tag.2.1 a.binding) (roleDST tag.2.1),
    b0Key (roleInput tag.2.1 b.binding) (roleDST tag.2.1))

/-- Raw B0 preimage pairs for the originally parsed presentation and each
parsed candidate from the publicly tagged field trials. -/
def registeredFieldB0Pairs (p : Profile) (S T U V : Nat) (rows : List Row) :
    List (ByteArray × ByteArray) :=
  ((rows.getLast?).bind fun original =>
    (rowCenter base original).bind fun c =>
      original.1.parsed.map fun a =>
        (taggedRows (limbs := limbs) (S := S) (T := T) (U := U) (V := V) p c rows).filterMap fun entry =>
          (fieldTag entry.1).bind fun tag => fieldB0Pair base a tag entry.2).getD []

theorem registeredFieldB0Pairs_length (p : Profile) (S T U V : Nat) (rows : List Row) :
    (registeredFieldB0Pairs base p S T U V rows).length ≤ (fieldRounds p).length * U := by
  unfold registeredFieldB0Pairs
  cases h : rows.getLast? with
  | none => simp
  | some original =>
    cases hc : rowCenter base original with
    | none => simp [hc]
    | some c =>
      cases ha : original.1.parsed with
      | none => simp [hc, ha]
      | some a =>
        simp only [Option.bind_some, hc, ha, Option.map_some, Option.getD_some, taggedRows]
        rw [← fieldTag_count (limbs := limbs) (S := S) (T := T) (U := U) (V := V) p c]
        exact length_filterMap_zip_le (A := Row) (choices (limbs := limbs) p S T U V c) rows.reverse.tail
          (fieldB0Pair base a)

theorem rowsFieldCollision_hasPair (p : Profile) (table : ByteArray → BindingDigest)
    (S T U V : Nat) (rows : List Row) (original : Row) (c : Center) (a : InnerDigestNative.Observation
      (SelectedOutput base) limbs base.transfer.reps)
    (old : rows.getLast? = some original) (center : rowCenter base original = some c)
    (parsed : original.1.parsed = some a) (hit : rowsFieldCollision base p table c a rows S T U V) :
    ∃ pair ∈ registeredFieldB0Pairs base p S T U V rows, collideAt table pair.1 pair.2 := by
  obtain ⟨r,i,row,b,mem,hb,bad⟩ := hit
  let role := r.map (scheduledRound p)
  refine ⟨(b0Key (roleInput role a.binding) (roleDST role),
    b0Key (roleInput role b.binding) (roleDST role)), ?_, bad⟩
  unfold registeredFieldB0Pairs
  simp only [old, Option.bind_some, center, parsed, Option.map_some, Option.getD_some]
  exact List.mem_filterMap.mpr ⟨_, mem, by simp [fieldTag, fieldB0Pair, role, hb]⟩

/-- Append exactly two ordinary SHA calls for each retained parsed field candidate. -/
def readFieldB0Pairs : List (ByteArray × ByteArray) → OracleComp Raw Bool
  | [] => pure false
  | (x,y) :: rest => do
    let dx ← raw (replayAddress 0 x)
    let dy ← raw (replayAddress 0 y)
    let later ← readFieldB0Pairs rest
    pure (decide (x ≠ y ∧ dx = dy) || later)

theorem readFieldB0Pairs_budget (pairs : List (ByteArray × ByteArray)) :
    IsQueryBoundP (readFieldB0Pairs pairs) rawShaQuery (2 * pairs.length) := by
  have one (k : ByteArray) : IsQueryBoundP (raw k) rawShaQuery 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  induction pairs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    rw [readFieldB0Pairs, List.length_cons, show 2 * (pairs.length + 1) = 1 + (1 + (2 * pairs.length + 0)) by omega]
    exact isQueryBoundP_bind (one _) (fun _ _ => isQueryBoundP_bind (one _) (fun _ _ =>
      isQueryBoundP_bind ih (fun _ _ => isQueryBoundP_pure _ _ _)))

/-- Field comparisons query the ordinary base SHA namespace. -/
theorem readFieldB0Pairs_range {reps : Nat} (pairs : List (ByteArray × ByteArray)) :
    IsQueryBoundP (readFieldB0Pairs pairs) (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0 := by
  have one (k : ByteArray) :
      IsQueryBoundP (raw (replayAddress 0 k)) (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun h => (h ⟨.inl k,rfl⟩).elim)
  induction pairs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    unfold readFieldB0Pairs
    exact isQueryBoundP_bind (m := 0) (one _) (fun _ _ => isQueryBoundP_bind (m := 0) (one _) (fun _ _ =>
      isQueryBoundP_bind (m := 0) ih (fun _ _ => isQueryBoundP_pure _ _ _)))

private theorem runPublic_bind_field {B : Type} (P : OracleComp Raw A) (next : A → OracleComp Raw B) (c : Cache) :
    runPublic (P >>= next) c = runPublic P c >>= fun z => runPublic (next z.1) z.2 := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

theorem readFieldB0Pairs_collision (pairs : List (ByteArray × ByteArray)) (c : Cache)
    (z : Bool × Cache) (hz : z ∈ support (runPublic (readFieldB0Pairs pairs) c)) (bad : z.1 = true) :
    RepresentativeCacheCollision z.2 := by
  induction pairs generalizing c z with
  | nil =>
    simp [readFieldB0Pairs, runPublic, StateT.run_pure] at hz
    subst z
    cases bad
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    rw [readFieldB0Pairs, runPublic_bind_field, mem_support_bind_iff] at hz
    obtain ⟨⟨dx,afterX⟩,hx,hz⟩ := hz
    rw [runPublic_bind_field, mem_support_bind_iff] at hz
    obtain ⟨⟨dy,afterY⟩,hy,hz⟩ := hz
    rw [runPublic_bind_field, mem_support_bind_iff] at hz
    obtain ⟨⟨later,afterAll⟩,hs,hz⟩ := hz
    simp only [runPublic, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
    rcases bad with ⟨ne,eq⟩ | others
    · have hleft := runPublic_read_cell _ _ _ hx
      have hright := runPublic_read_cell _ _ _ hy
      exact ⟨_,_,dx,dy,fun he => ne (replayAddress_eq_iff 0 0 x y |>.mp he).2,
        runPublic_extends _ _ _ hs _ _ (runPublic_extends _ _ _ hy _ _ hleft),
        runPublic_extends _ _ _ hs _ _ hright, congrArg InnerDigestSigning.p256Representative eq⟩
    · exact ih afterY (later,afterAll) hs others

def registeredFieldB0Extra (p : Profile) (U : Nat) : Nat := 2 * ((fieldRounds p).length * U)

theorem registeredFieldB0Extra_eq (p : Profile) (U : Nat) :
    registeredFieldB0Extra p U = match p with | .sharedBit => 2 * U | .separatePA => 258 * U := by
  cases p <;> simp [registeredFieldB0Extra, fieldRounds, ← Nat.mul_assoc]

def fieldB0Hit (H : ByteArray → BindingDigest) (pairs : List (ByteArray × ByteArray)) : Bool :=
  pairs.any fun (x,y) => decide (x ≠ y ∧ H x = H y)

theorem rowsFieldCollision_detected (table : ByteArray → BindingDigest) (p : Profile)
    (S T U V : Nat) (rows : List Row) (original : Row) (c : Center)
    (a : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps)
    (old : rows.getLast? = some original) (center : rowCenter base original = some c)
    (parsed : original.1.parsed = some a)
    (hit : rowsFieldCollision base p table c a rows S T U V) :
    fieldB0Hit table (registeredFieldB0Pairs base p S T U V rows) = true := by
  obtain ⟨pair,mem,bad⟩ := rowsFieldCollision_hasPair base p table S T U V rows original c a old center parsed hit
  exact List.any_eq_true.mpr ⟨pair,mem,decide_eq_true bad⟩

theorem readFieldB0Pairs_fixed (H : ByteArray → BindingDigest) (pairs : List (ByteArray × ByteArray)) :
    simulateQ (Signing.Table.fixed H) (readFieldB0Pairs pairs) =
      pure (fieldB0Hit (H ∘ replayAddress 0) pairs) := by
  induction pairs with
  | nil => simp [readFieldB0Pairs, fieldB0Hit]
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    simp [readFieldB0Pairs, fieldB0Hit, raw, Signing.Table.fixed, ih]

/-- A positive tagged original/candidate collision is detected when both
physical cells are read in the very same fixed table as the registered run. -/
theorem auditRegisteredFieldB0_fixed_sound (H : ByteArray → BindingDigest) (p : Profile)
    (S T U V : Nat) (rows : List Row) (original : Row) (c : Center)
    (a : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps)
    (old : rows.getLast? = some original) (center : rowCenter base original = some c)
    (parsed : original.1.parsed = some a)
    (hit : rowsFieldCollision base p (H ∘ replayAddress 0) c a rows S T U V) :
    simulateQ (Signing.Table.fixed H) (readFieldB0Pairs (registeredFieldB0Pairs base p S T U V rows)) =
      pure true := by
  rw [readFieldB0Pairs_fixed, rowsFieldCollision_detected base _ p S T U V rows original c a old center parsed hit]

/-- Preserve the actual output together with the probe result when invoking
the prefix-conditioned mixture law. The analytical and lazy executions
therefore refer to the same registered rows, not independent samples. -/
def registeredFieldB0Report (P : OracleComp Raw A) (rows : A → List Row)
    (p : Profile) (S T U V : Nat) : OracleComp Raw (A × Bool) :=
  P >>= fun result => Prod.mk result <$> readFieldB0Pairs (registeredFieldB0Pairs base p S T U V (rows result))

theorem registeredFieldB0Report_budget (P : OracleComp Raw A) (rows : A → List Row)
    (p : Profile) (S T U V q : Nat) (budget : IsQueryBoundP P rawShaQuery q) :
    IsQueryBoundP (registeredFieldB0Report base P rows p S T U V) rawShaQuery
      (q + registeredFieldB0Extra p U) := by
  refine isQueryBoundP_bind budget (fun result _ => ?_)
  rw [isQueryBoundP_map_iff]
  exact (readFieldB0Pairs_budget _).mono (Nat.mul_le_mul_left 2 (registeredFieldB0Pairs_length base p S T U V _))

private theorem runPublic_map_field {B : Type} (P : OracleComp Raw A) (f : A → B) (c : Cache) :
    runPublic (f <$> P) c = (fun z => (f z.1,z.2)) <$> runPublic P c := by
  simp only [runPublic, simulateQ_map, StateT.run_map]

/-- The probability that any tagged comparison finds unequal inputs with the
same digest, with the original output retained. The bound counts all public
SHA calls of the supplied execution from the empty table. -/
theorem registeredFieldB0Report_birthday (P : OracleComp Raw A) (rows : A → List Row)
    (p : Profile) (S T U V q : Nat) (budget : IsQueryBoundP P rawShaQuery q) :
    let Q := q + registeredFieldB0Extra p U
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base P rows p S T U V) (fun _ => none)}[z.2 = true] ≤
      ((Q * (Q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  intro Q
  change Pr{let z ← (Prod.fst <$> runPublic (registeredFieldB0Report base P rows p S T U V)
    (fun _ => none))}[z.2 = true] ≤ _
  rw [prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => ?_)).trans
    (ordinarySha_representative_birthday _ Q (distinctShaBudget_of_rawCount _ _
      (registeredFieldB0Report_budget base P rows p S T U V q budget) ∅))
  rw [registeredFieldB0Report, runPublic_bind_field, mem_support_bind_iff] at hz
  obtain ⟨⟨result,start⟩,_,hr⟩ := hz
  rw [runPublic_map_field, support_map] at hr
  obtain ⟨observe,hs,rfl⟩ := hr
  exact readFieldB0Pairs_collision _ _ _ hs bad

/-- Cutting at the prefix preserves the same lazy SHA state. The tail's
selected tagged probes share both the prefix cache and the row cache. -/
theorem registeredFieldB0Report_afterPrefix {B : Type} (setup : OracleComp Raw B)
    (tail : B → OracleComp Raw A) (rows : A → List Row) (p : Profile) (S T U V : Nat) (c : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (setup >>= tail) rows p S T U V) c =
      (runPublic setup c >>= fun z => Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (tail z.1) rows p S T U V) z.2) := by
  simp only [registeredFieldB0Report, bind_assoc, Signing.Table.run, runPublic, simulateQ_bind,
    StateT.run_bind, map_bind]

/-- Add the executed setup and suffix SHA budgets before charging the
registered B0 comparison reads. -/
theorem registeredFieldB0Report_afterPrefix_birthday {B : Type} (setup : OracleComp Raw B)
    (tail : B → OracleComp Raw A) (rows : A → List Row) (p : Profile) (S T U V qPrefix qRows : Nat)
    (prefixBudget : IsQueryBoundP setup rawShaQuery qPrefix)
    (rowsBudget : ∀ b, b ∈ support setup → IsQueryBoundP (tail b) rawShaQuery qRows) :
    let Q := qPrefix + qRows + registeredFieldB0Extra p U
    Pr{let z ← (runPublic setup (fun _ => none) >>= fun prior =>
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredFieldB0Report base (tail prior.1) rows p S T U V) prior.2)}[z.2 = true] ≤
      ((Q * (Q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  intro Q
  rw [← registeredFieldB0Report_afterPrefix]
  exact registeredFieldB0Report_birthday base (setup >>= tail) rows p S T U V (qPrefix+qRows)
    (isQueryBoundP_bind prefixBudget rowsBudget)

theorem registeredFieldB0Report_mixture (p : Profile) (S T U V : Nat)
    (P : OracleComp Raw A) (rows : A → List Row) (initial c : Cache)
    (fits : limbs*base.transfer.reps ≤ 65536)
    (covered : IsQueryBoundP P (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0)
    (agree : ∀ k, initial (replayAddress 0 k) = c k)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none) :
    ∃ supportKeys : Finset ByteArray,
      (do let ext ← $ᵗ (↥supportKeys → BindingDigest)
          let x ← samplePartnerCoins limbs base.transfer.reps T U V
          let outside := fun k => if h : k ∈ supportKeys then ext ⟨k,h⟩ else 0
          let H := partnerSHA c outside x
          let result ← simulateQ (Signing.Table.fixed H) P
          let table := fillSHA c (originalPartnerTable c outside x)
          pure (result,fieldB0Hit table (registeredFieldB0Pairs base p S T U V (rows result)))) =ᵈ
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredFieldB0Report base P rows p S T U V) initial := by
  classical
  have within : IsQueryBoundP (registeredFieldB0Report base P rows p S T U V)
      (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0 := by
    refine isQueryBoundP_bind (m := 0) covered (fun result _ => ?_)
    rw [isQueryBoundP_map_iff]
    exact readFieldB0Pairs_range _
  obtain ⟨ks,law⟩ := physicalClient_mixture fits initial c _ within agree fresh
  refine ⟨ks, ?_⟩
  apply EvalDistEq.trans _ law
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [registeredFieldB0Report, simulateQ_bind, simulateQ_map, readFieldB0Pairs_fixed, partnerSHA_original, map_pure]
  exact EvalDistEq.rfl

variable (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The actual registered row schedule has the mixed physical law even
with the selected tagged B0 probes appended. The extension includes the
probe addresses, keeps the physical register state, and uses the ordinary
SHA cache initialized by the prefix. -/
theorem registeredRawRows_fieldB0_mixture (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (shake : LocalShakeCache) (logs : Logs honest) (initial c : Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = c k) (fit : limbs*base.transfer.reps ≤ 65536) :
    let P := registeredRawRows base I v parsed req source keys p pk nonce wallet S T U V shake logs
    ∃ supportKeys : Finset ByteArray,
      (do let ext ← $ᵗ (↥supportKeys → BindingDigest)
          let x ← samplePartnerCoins limbs base.transfer.reps T U V
          let outside := fun k => if h : k ∈ supportKeys then ext ⟨k,h⟩ else 0
          let H := partnerSHA c outside x
          let words ← $ᵗ (Fin S → Prefix128)
          let result ← Prod.fst <$> (Prod.fst <$> (Prod.fst <$> MultiUser.DigestSigning.fixedRun H keys (compiled
            (registeredRows base I v parsed req source p pk nonce wallet S T U V words shake)
            (fun _ => none)) logs))
          let table := fillSHA c (originalPartnerTable c outside x)
          pure (result,fieldB0Hit table (registeredFieldB0Pairs base p S T U V result))) =ᵈ
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredFieldB0Report base P id p S T U V) initial := by
  intro P
  let e := basePoolEmbedding base.transfer.reps T U V
  have covered : IsQueryBoundP P (ReplayTable.outsideImage e) 0 := by
    apply isQueryBoundP_bind (n := 0) (m := 0)
    · rw [liftComp_eq_liftM]
      apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight _)
      rintro (_ | _) bad
      · exact False.elim bad
      · rfl
    · intro words _
      rw [isQueryBoundP_map_iff]
      exact registeredRows_addressRange base I v parsed req source keys p pk nonce wallet words shake logs
  obtain ⟨ks,law⟩ := registeredFieldB0Report_mixture base p S T U V P id initial c fit covered agree fresh
  refine ⟨ks, EvalDistEq.trans ?_ law⟩
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [P,registeredRawRows,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,simulateQ_map,
    MultiUser.DigestSigning.fixedRun,Functor.map_map,bind_assoc,id_eq]
  exact EvalDistEq.rfl

/-- The suffix's raw SHA allowance comes from the executed registered schedule
and real signing challenger. Public routed signing digests and the
challenger's own SHA read on each forwarded signing call are both counted. -/
theorem registeredRawRows_shaBudget (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (h s r rNative : Nat)
    (walletBound : IsQueryBoundP wallet (fun q => publicCost q = true) h)
    (signBound : IsQueryBoundP wallet (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ wire, IsQueryBoundP (source p pk nonce wire) (fun _ => True) r)
    (nativeBound : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (registeredRawRows base I v parsed req source keys p pk nonce wallet S T U V shake logs)
      rawShaQuery
      (passCount p limbs S T U V * (3*(h+2*r+rNative+2)+s) + fieldRoleCount p*U +
        passCount p limbs S T U V * s) := by
  have rawEq : rawShaQuery = (fun q : Raw.Domain => q.isRight = true) := by
    funext q
    cases q <;> simp [rawShaQuery]
  suffices budget :
      IsQueryBoundP (registeredRawRows base I v parsed req source keys p pk nonce wallet S T U V shake logs)
        (fun q => q.isRight = true)
        (passCount p limbs S T U V * (3*(h+2*r+rNative+2)+s) + fieldRoleCount p*U +
          passCount p limbs S T U V * s) by
    exact IsQueryBoundP.of_imp (fun q seen => congrFun rawEq q ▸ seen) budget
  unfold registeredRawRows
  rw [← Nat.zero_add (passCount p limbs S T U V * (3*(h+2*r+rNative+2)+s) + fieldRoleCount p*U +
    passCount p limbs S T U V * s)]
  apply isQueryBoundP_bind (n := 0)
  · rw [liftComp_eq_liftM]
    exact isQueryBoundP_liftM_isRight _
  · intro words _
    rw [isQueryBoundP_map_iff]
    apply run_challengerShaBudget
    · exact registeredRows_shaBudget base I v parsed req source p pk nonce wallet S T U V words shake _
        h s r rNative walletBound signBound sourceBound nativeBound
    · exact registeredRows_signBudget base I v parsed req source p pk nonce wallet S T U V words shake _
        s signBound

end DeviceBinding.AnonymousEnrollment.Search
