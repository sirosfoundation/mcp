-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAnchorFootprint
import DeviceBinding.SharedShaDirectOutsource
import DeviceBinding.SharedShaTargetOracle

/-! # Joint routing of public SHA bytes to XMD, binding and transfer targets

Each successful external draw installs its anchor in the simulator's SHA cache.
The client can subsequently request that same physical byte string directly.
-/
namespace DeviceBinding.SharedShaReplay.JointRouter
open OracleComp OracleSpec ENNReal SharedShaXmd

/-- The extra 128 bits of a direct target are discarded. XMD uses all 384 bits. -/
abbrev Site (limbs reps : Nat) := TargetKey ⊕ DirectRole limbs reps

def anchor {limbs reps : Nat} : Site limbs reps → ByteArray
  | .inl (dst,msg) => b0Key msg dst
  | .inr direct => directAddress direct

/-- The typed direct roles and the six XMD DSTs recognized by the raw router. -/
def RegisteredSite {limbs reps : Nat} : Site limbs reps → Prop
  | .inl (dst,_) => dst ∈ publicXmdTags
  | .inr _ => True

private theorem RegisteredSite.isAnchor {limbs reps : Nat} {site : Site limbs reps}
    (known : RegisteredSite site) : RegisteredAnchor limbs reps (anchor site) := by
  rcases site with ⟨dst,msg⟩ | role
  · exact registeredAnchor_b0 known
  · exact registeredAnchor_direct role

private theorem readDirect_b0_none {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {dst msg : ByteArray} (known : dst ∈ publicXmdTags) : readDirect limbs reps (b0Key msg dst) = none := by
  cases read : readDirect limbs reps (b0Key msg dst) with
  | none => rfl
  | some role =>
    have xmd := (readAuthenticationB0_spec (b0Key msg dst) dst msg).mpr ⟨known,rfl⟩
    rw [readDirect_sound fits _ _ read, directAddress_not_initial] at xmd
    cases xmd

private def readSite (limbs reps : Nat) (key : ByteArray) : Option (Site limbs reps) :=
  match readDirect limbs reps key with
  | some role => some (.inr role)
  | none => (readAuthenticationB0 key).map Sum.inl

private theorem readSite_anchor {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {site : Site limbs reps} (known : RegisteredSite site) : readSite limbs reps (anchor site) = some site := by
  rcases site with ⟨dst,msg⟩ | role
  · have xmd := (readAuthenticationB0_spec (b0Key msg dst) dst msg).mpr ⟨known,rfl⟩
    simp only [anchor, readSite, readDirect_b0_none fits known, xmd, Option.map_some]
  · simp only [anchor, readSite, readDirect_address fits role]

private inductive Step (K A : Type) where
  | coins (draw : ProbComp A)
  | word (key : K) (answer : Word48 → ProbComp A)

private noncomputable def Step.external {K A : Type} : Step K A → OracleComp (Signing.Table.Spec K Word48) A
  | .coins p => liftComp p _
  | .word key answer => do
    let w ← (Signing.Table.Spec K Word48).query (.inr key)
    liftComp (answer w) _

private noncomputable def Step.fresh {K A : Type} : Step K A → ProbComp A
  | .coins p => p
  | .word _ answer => ($ᵗ Word48) >>= answer

private def Step.Safe {K A : Type} (address : K → ByteArray) (base : Cache) :
    Step K (Option A × Cache) → Prop
  | .coins p => ∀ z ∈ support p, z.1 ≠ none → Extends base z.2
  | .word site answer => base (address site) = none ∧
      ∀ w z, z ∈ support (answer w) → z.1 ≠ none → Extends base z.2 ∧
        ∃ v, z.2 (address site) = some v

private abbrev Descriptor (K : Type) := (t : Raw.Domain) → Cache → Step K (Option (Raw.Range t) × Cache)

private noncomputable def execExternal {K A : Type} (steps : Descriptor K) (P : OracleComp Raw A) :
    Cache → OracleComp (Signing.Table.Spec K Word48) (Option A × Cache) :=
  OracleComp.recOn (motive := fun _ => Cache → OracleComp (Signing.Table.Spec K Word48) (Option A × Cache)) P
    (fun a c => pure (some a,c)) fun t _ resume c => do
      let z ← (steps t c).external
      match z.1 with
      | none => pure (none,z.2)
      | some v => resume v z.2

private theorem execExternal_query {K A : Type} (steps : Descriptor K) (t : Raw.Domain)
    (next : Raw.Range t → OracleComp Raw A) (c : Cache) :
    execExternal steps (Raw.query t >>= next) c = (do
      let z ← (steps t c).external
      match z.1 with
      | none => pure (none,z.2)
      | some v => execExternal steps (next v) z.2) := rfl

private theorem execExternal_single {K : Type} (steps : Descriptor K) (t : Raw.Domain) (c : Cache) :
    execExternal steps (Raw.query t) c = (steps t c).external := by
  conv_lhs => rw [← bind_pure (Raw.query t : OracleComp Raw (Raw.Range t))]
  rw [execExternal_query]
  have finish (z : Option (Raw.Range t) × Cache) :
      (match z.1 with
      | none => pure (none,z.2)
      | some v => execExternal steps (pure v) z.2) = pure z := by
    obtain ⟨o,c'⟩ := z
    cases o <;> rfl
  simp only [finish, bind_pure]

private def Covered {K : Type} (address : K → ByteArray) (tc : Signing.Table.Cache K Word48)
    (c : Cache) : Prop := ∀ j w, tc j = some w → ∃ d, c (address j) = some d

private theorem covers_extend {K : Type} {address : K → ByteArray} {tc : Signing.Table.Cache K Word48}
    {c c' : Cache} (cover : Covered address tc c) (inc : Extends c c') : Covered address tc c' := by
  intro j w hw
  obtain ⟨d,mem⟩ := cover j w hw
  exact ⟨d,inc _ _ mem⟩

private theorem covers_insert {K : Type} [DecidableEq K] {address : K → ByteArray} {tc : Signing.Table.Cache K Word48}
    {c : Cache} (cover : Covered address tc c) (j : K) (w : Word48)
    (init : ∃ v, c (address j) = some v) : Covered address (Function.update tc j (some w)) c := by
  intro k x hk
  by_cases e : k = j
  · simpa only [e] using init
  · exact cover k x (by simpa only [Function.update_of_ne e] using hk)

private noncomputable def run {K A : Type} [DecidableEq K] (P : OracleComp (Signing.Table.Spec K Word48) A)
    (c : Signing.Table.Cache K Word48) : ProbComp A := Signing.Table.run (fun _ => $ᵗ Word48) P c

private theorem liftTable {K A : Type} [DecidableEq K] (U : ProbComp A)
    (c : Signing.Table.Cache K Word48) :
    (simulateQ (Signing.Table.impl (fun _ : K => $ᵗ Word48))
      (liftComp U (Signing.Table.Spec K Word48))).run c = (fun a => (a,c)) <$> U := by
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t σ
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48))
    (liftM ((Signing.Table.Spec K Word48).query (.inl t)) : OracleComp _ (unifSpec.Range t))).run σ = _
  rw [simulateQ_spec_query]
  simp [Signing.Table.impl, StateT.run_lift]

private theorem liftThen {K A B : Type} [DecidableEq K] (U : ProbComp A)
    (next : A → OracleComp (Signing.Table.Spec K Word48) B) (c : Signing.Table.Cache K Word48) :
    run (liftComp U _ >>= next) c = (U >>= fun a => run (next a) c) := by
  simp only [run, Signing.Table.run, simulateQ_bind, StateT.run_bind, liftTable, bind_map_left, map_bind]

private theorem missThen {K A : Type} [DecidableEq K] (site : K)
    (next : Word48 → OracleComp (Signing.Table.Spec K Word48) A) (c : Signing.Table.Cache K Word48)
    (miss : c site = none) : run (K := K) ((liftM ((Signing.Table.Spec K Word48).query (.inr site)) : OracleComp (Signing.Table.Spec K Word48) Word48) >>= next) c =
      (($ᵗ Word48) >>= fun word => run (next word) (Function.update c site (some word))) := by
  simp only [run, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
  simp [Signing.Table.impl, StateT.run, miss, bind_map_left]
  rfl

private theorem external_law {K A : Type} [DecidableEq K] (steps : Descriptor K) (address : K → ByteArray)
    (safe : ∀ t c, (steps t c).Safe address c)
    (same : ∀ t c, (steps t c).fresh =ᵈ authenticationShaStep readAuthenticationB0 true t c)
    (P : OracleComp Raw A) (c : Cache) (tc : Signing.Table.Cache K Word48) (cover : Covered address tc c) :
    run (execExternal steps P c) tc =ᵈ runAuthenticationSha readAuthenticationB0 true P c := by
  induction P using OracleComp.inductionOn generalizing c tc with
  | pure o =>
    change Signing.Table.run _ (pure _) _ =ᵈ pure _
    simp [Signing.Table.run]
  | query_bind t next ih =>
    rw [execExternal_query, runAuthenticationSha_query_bind]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (same t c) _)
    change run ((steps t c).external >>= _) tc =ᵈ ((steps t c).fresh >>= _)
    have valid := safe t c
    generalize hdesc : steps t c = b at valid ⊢
    cases b with
    | coins p =>
      rw [Step.external, liftThen (K := K), Step.fresh]
      refine EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
      cases h : z.1 with
      | none => simp [run, Signing.Table.run]
      | some v => exact ih v z.2 tc (covers_extend cover (valid z hz (by simp [h])))
    | word j act =>
      obtain ⟨unseen,survives⟩ := valid
      have miss : tc j = none := by
        cases hh : tc j with
        | none => rfl
        | some a =>
          obtain ⟨d,hd⟩ := cover j a hh
          simp [unseen] at hd
      rw [Step.external, Step.fresh, bind_assoc, missThen (K := K) _ _ _ miss, bind_assoc]
      refine EvalDistEq.bind_congr_of_support _ (fun w _ => ?_)
      rw [liftThen (K := K)]
      refine EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
      cases h : z.1 with
      | none => simp [run, Signing.Table.run]
      | some v =>
        obtain ⟨inc,occupied⟩ := survives w z hz (by simp [h])
        exact ih v z.2 _ (covers_insert (covers_extend cover inc) j w occupied)

private noncomputable def registeredStep (limbs reps : Nat) : Descriptor (Site limbs reps)
  | .inl n, table => .coins (directStep (.inl n) table)
  | .inr key, table =>
    match readDirect limbs reps key with
    | some role =>
      if table key = none then
        .word (.inr role) fun w => pure (some w.1, Function.update table key (some w.1))
      else .coins (directStep (.inr key) table)
    | none =>
      match readAuthenticationB0 key with
      | none => .coins (directStep (.inr key) table)
      | some (dst,msg) =>
        if table (b0Key msg dst) = none then
          .word (.inl (dst,msg)) fun w => programTarget table msg dst w >>= readExpanded key
        else .coins (lazyExpansion table msg dst >>= readExpanded key)

private theorem registeredStep_enrolls {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {site : Site limbs reps} (known : RegisteredSite site) {table : Cache} (miss : table (anchor site) = none) :
    ∃ answer, registeredStep limbs reps (.inr (anchor site)) table = Step.word site answer := by
  rcases site with ⟨dst,msg⟩ | role
  · have xmd := (readAuthenticationB0_spec (b0Key msg dst) dst msg).mpr ⟨known,rfl⟩
    change table (b0Key msg dst) = none at miss
    refine ⟨fun w => programTarget table msg dst w >>= readExpanded (b0Key msg dst), ?_⟩
    simp only [anchor, registeredStep, readDirect_b0_none fits known, xmd, miss, ite_true]
  · change table (directAddress role) = none at miss
    refine ⟨fun w => pure (some w.1, Function.update table (directAddress role) (some w.1)), ?_⟩
    simp only [anchor, registeredStep, readDirect_address fits role, miss, ite_true]

private theorem directFresh (key : ByteArray) (table : Cache) (miss : table key = none) :
    (($ᵗ Word48) >>= fun w => pure (some w.1, Function.update table key (some w.1))) =ᵈ
      directStep (.inr key) table := by
  simp only [directStep, runPublic, simulateQ_spec_query, Signing.Table.impl, StateT.run, miss,
    SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, Functor.map_map]
  rw [← bind_pure_comp]
  apply EvalDistEq.bind_congr_of_support ($ᵗ BindingDigest)
  intro d _
  exact EvalDistEq.bind_const _ _

private theorem registered_law {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (t : Raw.Domain)
    (table : Cache) : (registeredStep limbs reps t table).fresh =ᵈ
      authenticationShaStep readAuthenticationB0 true t table := by
  cases t with
  | inl n => rfl
  | inr key =>
    cases hd : readDirect limbs reps key with
    | some role =>
      have disjoint := (readDirect_sound fits _ _ hd) ▸ directAddress_not_initial role
      by_cases miss : table key = none
      · simpa only [registeredStep, hd, miss, ite_true, Step.fresh, authenticationShaStep,
          disjoint] using directFresh key table miss
      · simp [registeredStep, hd, miss, Step.fresh, authenticationShaStep, disjoint]
    | none =>
      cases hx : readAuthenticationB0 key with
      | none => simp [registeredStep, hd, hx, Step.fresh, authenticationShaStep]
      | some site =>
        obtain ⟨dst,msg⟩ := site
        by_cases miss : table (b0Key msg dst) = none <;>
          simp [registeredStep, hd, hx, miss, Step.fresh, authenticationShaStep, bind_assoc]

private theorem registered_safe {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (t : Raw.Domain)
    (table : Cache) : (registeredStep limbs reps t table).Safe anchor table := by
  cases t with
  | inl n => exact fun z hz _ => directStep_extends _ _ z hz
  | inr key =>
    cases hd : readDirect limbs reps key with
    | some role =>
      have hk := readDirect_sound fits _ _ hd
      by_cases miss : table key = none
      · simp only [registeredStep, hd, miss, ite_true, Step.Safe, anchor]
        refine ⟨hk ▸ miss, ?_⟩
        intro w z hz _
        obtain rfl : z = (some w.1, Function.update table key (some w.1)) := by simpa using hz
        refine ⟨?_, ⟨w.1, ?_⟩⟩
        · intro k v held
          have ne : k ≠ key := fun eq => by simp [eq, miss] at held
          simpa [Function.update_of_ne ne] using held
        · rw [← hk]
          exact Function.update_self ..
      · simpa only [registeredStep, hd, miss, ite_false, Step.Safe] using
          (fun z hz (_ : z.1 ≠ none) => directStep_extends (.inr key) table z hz)
    | none =>
      cases hx : readAuthenticationB0 key with
      | none =>
        simpa only [registeredStep, hd, hx, Step.Safe] using
          (fun z hz (_ : z.1 ≠ none) => directStep_extends (.inr key) table z hz)
      | some site =>
        obtain ⟨dst,msg⟩ := site
        have hk := ((readAuthenticationB0_spec key dst msg).mp hx).2
        by_cases miss : table (b0Key msg dst) = none
        · simp only [registeredStep, hd, hx, miss, ite_true, Step.Safe, anchor]
          refine ⟨trivial, ?_⟩
          intro w z hz ok
          obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          obtain ⟨accept, grows, occupied⟩ := readExpanded_accepts key r z hz ok
          have first := (programTarget_success hr accept 0).2.1
          exact ⟨fun k x h => grows k x (first k x h), hk ▸ occupied⟩
        · simp only [registeredStep, hd, hx, miss, ite_false, Step.Safe]
          intro z hz ok
          obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have first := lazyExpansion_extends table _ _ r hr
          have grows := (readExpanded_accepts key r z hz ok).2.1
          exact fun k x h => grows k x (first k x h)

/-- Every raw caller, including the signer, can request any physical address.
Registered direct roles use a single digest; XMD roles use a full expansion. -/
noncomputable def jointClient (limbs reps : Nat) {A : Type} (P : OracleComp Raw A) (table : Cache) :=
  execExternal (registeredStep limbs reps) P table

theorem jointClient_lazy {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {A : Type} (P : OracleComp Raw A) (table : Cache) :
    Signing.Table.run (fun _ => $ᵗ Word48) (jointClient limbs reps P table) (fun _ => none) =ᵈ
      runAuthenticationSha readAuthenticationB0 true P table := by
  apply external_law _ anchor (registered_safe fits) (registered_law fits)
  intro _ _ he
  contradiction

/-- Two-sided comparison on every observable event, with a single loss for
all registered XMD, binding and transfer targets and arbitrary public reads. -/
theorem publicSha_jointTargets {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {A : Type} (P : OracleComp Raw A) (q : Nat) (queries : IsQueryBoundP P rawShaQuery q)
    (initial : Cache) (keys : Finset ByteArray) (covered : Covers keys initial) (event : A → Prop) :
    let physical := Pr{let x ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[event x]
    let simulated := Signing.Table.run (fun _ => $ᵗ Word48) (jointClient limbs reps P initial) (fun _ => none)
    let reduced := Pr{let z ← simulated}[∃ x, z.1 = some x ∧ event x]
    let loss := (q : ℝ≥0∞) * stageLoss (keys.card + 4*q) 0
    physical ≤ reduced + loss ∧ reduced ≤ physical + loss := by
  dsimp only
  rw [(jointClient_lazy fits P initial).prEvent_eq]
  exact ⟨publicAuthenticationSha_pr_le_program _ P q queries initial keys covered event,
    authenticationSha_program_pr_le_public _ P q queries initial keys covered event⟩

abbrev chargedSite {limbs reps : Nat} (t : (Signing.Table.Spec (Site limbs reps) Word48).Domain) : Prop :=
  t matches .inr _

private theorem coins_zero {limbs reps : Nat} {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Signing.Table.Spec (Site limbs reps) Word48)) chargedSite 0 := by
  rw [liftComp_eq_liftM]
  refine (isQueryBoundP_congr_pred (fun t => ?_)).2 (isQueryBoundP_liftM_isRight P)
  cases t <;> rfl

private theorem step_one {limbs reps : Nat} {A : Type} (step : Step (Site limbs reps) A) :
    IsQueryBoundP step.external chargedSite 1 := by
  cases step with
  | coins p => exact (coins_zero p).mono (by decide)
  | word j answer =>
    unfold Step.external
    rw [← Nat.add_zero 1]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun a _ => coins_zero (answer a))

/-- Every external word request is charged to a physical SHA query. Private
coins, repeated reads and the three physical blocks of XMD incur no hidden
requests beyond the raw caller's budget. -/
theorem jointClient_queryBound {limbs reps : Nat} {A : Type} (P : OracleComp Raw A)
    (q : Nat) (queries : IsQueryBoundP P rawShaQuery q) (initial : Cache) :
    IsQueryBoundP (jointClient limbs reps P initial) chargedSite q := by
  unfold jointClient
  induction P using OracleComp.inductionOn generalizing q initial with
  | pure o => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at queries
    rw [execExternal_query]
    cases t with
    | inl n =>
      change IsQueryBoundP (liftComp (directStep (.inl n) initial) _ >>= _) _ _
      rw [← Nat.zero_add q]
      apply isQueryBoundP_bind (coins_zero _) (fun z _ => ?_)
      split
      · exact isQueryBoundP_pure _ _ _
      · rename_i a ha
        exact ih a q (by simpa [rawShaQuery] using queries.2 a) z.2
    | inr key =>
      have positive : 0 < q := queries.1.resolve_left (by simp [rawShaQuery])
      have count : 1 + (q - 1) = q := by omega
      rw [← count]
      apply isQueryBoundP_bind (step_one _) (fun z _ => ?_)
      split
      · exact isQueryBoundP_pure _ _ _
      · rename_i a ha
        exact ih a (q-1) (by simpa only [rawShaQuery, ite_true] using queries.2 a) z.2

/-- Physical readback of an external word. A single SHA role takes its first
256 bits. An XMD role must reproduce the entire word on its registered
three SHA addresses, including after any extension of the table. -/
def Represents {limbs reps : Nat} (physical : Cache) : Site limbs reps → Word48 → Prop
  | .inr role, w => physical (directAddress role) = some w.1
  | .inl (dst,msg), w =>
      (∃ first, physical (b0Key msg dst) = some first) ∧
        ∀ later, Extends physical later → runPublic (expand msg dst) later = pure (w,later)

private theorem Represents.occupied {limbs reps : Nat} {c : Cache} {site : Site limbs reps} {w : Word48}
    (h : Represents c site w) : ∃ v, c (anchor site) = some v := by
  rcases site with ⟨dst,msg⟩ | role
  · exact h.1
  · exact ⟨_,h⟩

private theorem Represents.extends {limbs reps : Nat} {c later : Cache} {site : Site limbs reps} {w : Word48}
    (h : Represents c site w) (grows : Extends c later) : Represents later site w := by
  rcases site with ⟨dst,msg⟩ | role
  · obtain ⟨⟨word, first⟩, read⟩ := h
    exact ⟨⟨word,grows _ _ first⟩, fun last more => read last (fun k v old => more k v (grows k v old))⟩
  · exact grows _ _ h

/-- Every word drawn from the external table in a successful execution
remains publicly readable in the completed SHA cache. -/
def CacheAgreement {limbs reps : Nat} (physical : Cache)
    (external : Signing.Table.Cache (Site limbs reps) Word48) : Prop :=
  ∀ site w, external site = some w → Represents physical site w

/-- Every occupied registered SHA anchor has a corresponding external word. -/
def AnchorCoverage {limbs reps : Nat} (physical : Cache)
    (external : Signing.Table.Cache (Site limbs reps) Word48) : Prop :=
  ∀ site, RegisteredSite site → physical (anchor site) ≠ none → external site ≠ none

private def Step.PreservesEmpty {limbs reps : Nat} {A : Type} (table : Cache) :
    Step (Site limbs reps) (Option A × Cache) → Prop
  | .coins p => ∀ z ∈ support p, ∀ site : Site limbs reps, RegisteredSite site →
      table (anchor site) = none → z.2 (anchor site) = none
  | .word j answer => ∀ w z, z ∈ support (answer w) → ∀ site : Site limbs reps, RegisteredSite site → site ≠ j →
      table (anchor site) = none → z.2 (anchor site) = none

private theorem directStep_empty {limbs reps : Nat} {table : Cache} {key : ByteArray}
    {z : Option BindingDigest × Cache} (hit : z ∈ support (directStep (.inr key) table))
    (site : Site limbs reps) (empty : table (anchor site) = none)
    (different : anchor site ≠ key ∨ table key ≠ none) : z.2 (anchor site) = none := by
  by_cases same : anchor site = key
  · exact (different.resolve_left (fun h => h same) (same ▸ empty)).elim
  · exact (directStep_other (.inr key) same hit).trans empty

private theorem registered_preservesEmpty {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (t : Raw.Domain) (table : Cache) : (registeredStep limbs reps t table).PreservesEmpty table := by
  cases t with
  | inl n =>
    intro z hit site _ empty
    exact (directStep_other (.inl n) trivial hit).trans empty
  | inr key =>
    have atAnchor {site : Site limbs reps} (known : RegisteredSite site) (same : anchor site = key) :
        readSite limbs reps key = some site := same ▸ readSite_anchor fits known
    cases hd : readDirect limbs reps key with
    | some role =>
      by_cases miss : table key = none
      · simp only [registeredStep, hd, miss, ite_true, Step.PreservesEmpty]
        intro w z hit site known other empty
        obtain rfl : z = (some w.1, Function.update table key (some w.1)) := by simpa using hit
        have different : anchor site ≠ key := fun same => other (Option.some.inj
          (by simpa only [readSite, hd] using (atAnchor known same).symm))
        exact (Function.update_of_ne different (some w.1) table).trans empty
      · simp only [registeredStep, hd, miss, ite_false, Step.PreservesEmpty]
        intro z hit site _ empty
        exact directStep_empty hit site empty (Or.inr miss)
    | none =>
      cases hx : readAuthenticationB0 key with
      | none =>
        simp only [registeredStep, hd, hx, Step.PreservesEmpty]
        intro z hit site known empty
        have different : anchor site ≠ key := by
          intro same
          have decoded := atAnchor known same
          simp [readSite, hd, hx] at decoded
        exact directStep_empty hit site empty (Or.inl different)
      | some xmd =>
        obtain ⟨dst,msg⟩ := xmd
        have physical := ((readAuthenticationB0_spec key dst msg).mp hx).2
        by_cases miss : table (b0Key msg dst) = none
        · simp only [registeredStep, hd, hx, miss, ite_true, Step.PreservesEmpty]
          intro w z hit site known other empty
          have different : anchor site ≠ key := fun same => other (Option.some.inj
            (by simpa only [readSite, hd, hx, Option.map_some] using (atAnchor known same).symm))
          exact (programTarget_readExpanded_other known.isAnchor hx different hit).trans empty
        · simp only [registeredStep, hd, hx, miss, ite_false, Step.PreservesEmpty]
          intro z hit site known empty
          have different : anchor site ≠ key := fun same => miss (physical ▸ same ▸ empty)
          exact (lazyExpansion_readExpanded_other known.isAnchor hx different hit).trans empty

private def Step.Installs {limbs reps : Nat} {A : Type} :
    Step (Site limbs reps) (Option A × Cache) → Prop
  | .coins _ => True
  | .word site answer => ∀ w z, z ∈ support (answer w) → z.1 ≠ none → Represents z.2 site w

private theorem registered_installs {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (t : Raw.Domain)
    (table : Cache) : (registeredStep limbs reps t table).Installs := by
  cases t with
  | inl n => trivial
  | inr key =>
    cases hd : readDirect limbs reps key with
    | some role =>
      have hk := readDirect_sound fits _ _ hd
      by_cases miss : table key = none
      · simp only [registeredStep, hd, miss, ite_true, Step.Installs]
        intro w z hz _
        obtain rfl : z = (some w.1, Function.update table key (some w.1)) := by simpa using hz
        change Function.update table key (some w.1) (directAddress role) = some w.1
        rw [← hk, Function.update_self]
      · simp [registeredStep, hd, miss, Step.Installs]
    | none =>
      cases hx : readAuthenticationB0 key with
      | none => simp [registeredStep, hd, hx, Step.Installs]
      | some site =>
        obtain ⟨dst,msg⟩ := site
        have hk := ((readAuthenticationB0_spec key dst msg).mp hx).2
        by_cases miss : table (b0Key msg dst) = none
        · simp only [registeredStep, hd, hx, miss, ite_true, Step.Installs]
          intro w z hz ok
          obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          obtain ⟨accept,grows,occupied⟩ := readExpanded_accepts key r z hz ok
          exact ⟨hk ▸ occupied, fun later more => programTarget_public_requery hr accept
            (fun k v old => more k v (grows k v old))⟩
        · simp [registeredStep, hd, hx, miss, Step.Installs]

private theorem external_miss {limbs reps : Nat} {c : Cache} {tc : Signing.Table.Cache (Site limbs reps) Word48}
    (agree : CacheAgreement c tc) {site : Site limbs reps} (fresh : c (anchor site) = none) :
    tc site = none := by
  cases cell : tc site with
  | none => rfl
  | some w =>
    obtain ⟨v,hv⟩ := (agree site w cell).occupied
    simp [fresh] at hv

private theorem word_step_support {limbs reps : Nat} {A : Type} {site : Site limbs reps}
    {answer : Word48 → ProbComp A} {tc : Signing.Table.Cache (Site limbs reps) Word48} (miss : tc site = none)
    {out : A × Signing.Table.Cache (Site limbs reps) Word48}
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48)) (Step.word site answer).external).run tc)) :
    ∃ w z, z ∈ support (answer w) ∧ out = (z, Function.update tc site (some w)) := by
  have lookup : ((Signing.Table.impl (fun _ : Site limbs reps => $ᵗ Word48) (.inr site)).run tc) =
      (fun w => (w,Function.update tc site (some w))) <$> ($ᵗ Word48) := by
    simp [Signing.Table.impl, StateT.run, miss]
    rfl
  simp only [Step.external, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, lookup, bind_map_left,
    liftTable, mem_support_bind_iff, support_map] at hit
  obtain ⟨w,_,z,hz,rfl⟩ := hit
  exact ⟨w,z,hz,rfl⟩

private theorem agreement_step {limbs reps : Nat} {A : Type}
    (s : Step (Site limbs reps) (Option A × Cache)) (c : Cache) (tc : Signing.Table.Cache (Site limbs reps) Word48)
    (safe : s.Safe anchor c) (installs : s.Installs) (agree : CacheAgreement c tc)
    (out : (Option A × Cache) × Signing.Table.Cache (Site limbs reps) Word48)
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48)) s.external).run tc))
    (ok : out.1.1 ≠ none) : CacheAgreement out.1.2 out.2 := by
  cases s with
  | coins p =>
    simp only [Step.external, liftTable, support_map] at hit
    obtain ⟨z,hz,rfl⟩ := hit
    exact fun site w cell => (agree site w cell).extends (safe z hz ok)
  | word site answer =>
    obtain ⟨fresh,survives⟩ := safe
    obtain ⟨w,z,hz,rfl⟩ := word_step_support (external_miss agree fresh) hit
    intro k word cell
    by_cases same : k = site
    · subst k
      simp only [Function.update_self, Option.some.injEq] at cell
      subst word
      exact installs w z hz ok
    · exact (agree k word (by simpa only [Function.update_of_ne same] using cell)).extends (survives w z hz ok).1

private theorem anchorCoverage_step {limbs reps : Nat} {A : Type}
    (s : Step (Site limbs reps) (Option A × Cache)) (c : Cache) (tc : Signing.Table.Cache (Site limbs reps) Word48)
    (safe : s.Safe anchor c) (preserves : s.PreservesEmpty c) (agree : CacheAgreement c tc)
    (cover : AnchorCoverage c tc) (out : (Option A × Cache) × Signing.Table.Cache (Site limbs reps) Word48)
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48)) s.external).run tc)) :
    AnchorCoverage out.1.2 out.2 := by
  have initiallyEmpty {site : Site limbs reps} (known : RegisteredSite site) (empty : tc site = none) :
      c (anchor site) = none := Classical.byContradiction fun held => cover site known held empty
  cases s with
  | coins p =>
    simp only [Step.external, liftTable, support_map] at hit
    obtain ⟨z,hz,rfl⟩ := hit
    intro site known held empty
    exact held (preserves z hz site known (initiallyEmpty known empty))
  | word j answer =>
    obtain ⟨w,z,hz,rfl⟩ := word_step_support (external_miss agree safe.1) hit
    intro site known held empty
    have other : site ≠ j := by
      rintro rfl
      simp only [Function.update_self, reduceCtorEq] at empty
    have oldEmpty : tc site = none := (Function.update_of_ne other (some w) tc).symm.trans empty
    exact held (preserves w z hz site known other (initiallyEmpty known oldEmpty))

/-- The stateful joint router preserves agreement for every adaptive prefix
with a successful outcome. This compares the actual completed external
table and raw table pathwise, including public reads before verification. -/
theorem jointClient_cacheAgreement {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) (c : Cache) (tc : Signing.Table.Cache (Site limbs reps) Word48)
    (agree : CacheAgreement c tc) (out : (Option A × Cache) × Signing.Table.Cache (Site limbs reps) Word48)
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48)) (jointClient limbs reps P c)).run tc))
    (ok : out.1.1 ≠ none) : CacheAgreement out.1.2 out.2 := by
  induction P using OracleComp.inductionOn generalizing c tc with
  | pure a =>
    change out ∈ support (pure ((some a,c),tc) : ProbComp _) at hit
    have val : out = ((some a,c),tc) := by simpa using hit
    exact val ▸ agree
  | query_bind t next ih =>
    rw [jointClient,execExternal_query, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hit
    obtain ⟨⟨⟨o,c'⟩,tc'⟩,step,tail⟩ := hit
    cases o with
    | none =>
      have failed : out = ((none,c'),tc') := by simpa using tail
      exact (ok (congrArg (fun z => z.1.1) failed)).elim
    | some a =>
      exact ih a c' tc' (agreement_step _ c tc (registered_safe fits t c) (registered_installs fits t c)
        agree _ step (by simp)) tail

/-- On every successful adaptive run, each held registered SHA anchor has a
word in the external table, provided the two tables matched initially. -/
theorem jointClient_anchorCoverage {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) (c : Cache) (tc : Signing.Table.Cache (Site limbs reps) Word48)
    (agree : CacheAgreement c tc) (cover : AnchorCoverage c tc)
    (out : (Option A × Cache) × Signing.Table.Cache (Site limbs reps) Word48)
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48)) (jointClient limbs reps P c)).run tc))
    (ok : out.1.1 ≠ none) : AnchorCoverage out.1.2 out.2 := by
  induction P using OracleComp.inductionOn generalizing c tc with
  | pure a =>
    change out ∈ support (pure ((some a,c),tc) : ProbComp _) at hit
    obtain rfl : out = ((some a,c),tc) := by simpa using hit
    exact cover
  | query_bind t next ih =>
    rw [jointClient,execExternal_query, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hit
    obtain ⟨⟨⟨o,c'⟩,tc'⟩,step,tail⟩ := hit
    cases o with
    | none =>
      have failed : out = ((none,c'),tc') := by simpa using tail
      exact (ok (congrArg (fun z => z.1.1) failed)).elim
    | some a =>
      have safe := registered_safe fits t c
      exact ih a c' tc' (agreement_step _ c tc safe (registered_installs fits t c) agree _ step (by simp))
        (anchorCoverage_step _ c tc safe (registered_preservesEmpty fits t c) agree cover _ step) tail

/-- A successful first raw read of a registered anchor enrolls the external
word at exactly that site. The resulting physical cache represents that word. -/
theorem jointClient_firstAnchor {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {site : Site limbs reps} (known : RegisteredSite site) {c : Cache}
    {tc : Signing.Table.Cache (Site limbs reps) Word48} (agree : CacheAgreement c tc)
    (fresh : c (anchor site) = none) {out : (Option BindingDigest × Cache) × Signing.Table.Cache (Site limbs reps) Word48}
    (hit : out ∈ support ((simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48))
      (jointClient limbs reps (Raw.query (.inr (anchor site))) c)).run tc)) (ok : out.1.1 ≠ none) :
    ∃ w, out.2 = Function.update tc site (some w) ∧ Represents out.1.2 site w := by
  obtain ⟨answer,chosen⟩ := registeredStep_enrolls fits known fresh
  have installs := registered_installs fits (.inr (anchor site)) c
  rw [jointClient, execExternal_single, chosen] at hit
  rw [chosen] at installs
  obtain ⟨w,z,hz,rfl⟩ := word_step_support (external_miss agree fresh) hit
  exact ⟨w,rfl,installs w z hz ok⟩

end DeviceBinding.SharedShaReplay.JointRouter
