-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaNativeTargets

/-! # Lazy native challenge cells behind a publicly readable SHA simulation

The native caches retain a full 384-bit sampling word per addressed role.
For a scalar lookup the public answer is only its residue. The simulator
stores its completed word separately so a public reread sees identical bytes.
-/
namespace DeviceBinding.SharedShaReplay.JointRouter
open OracleComp OracleSpec SharedShaXmd
open Classical
set_option exponentiation.threshold 1024

abbrev NativeTablePort (limbs reps : Nat) := Signing.Table.Spec (NativeKey limbs reps) FieldWord
abbrev WordTable (limbs reps : Nat) := Signing.Table.Cache (Site limbs reps) Word48
abbrev NativeTable (limbs reps : Nat) := Signing.Table.Cache (NativeKey limbs reps) FieldWord

/-- Real native challenge ports with their three different output types.
The caller supplies the honest inner-digest and signing handlers separately. -/
noncomputable def lowerNative {limbs reps : Nat}
    (inner : ByteArray → OracleComp (NativeTablePort limbs reps) BindingDigest)
    (signer : ByteArray → OracleComp (NativeTablePort limbs reps) (Option (Signing.Signature P256Scalar))) :
    QueryImpl (InnerDigestNative.Source limbs reps) (OracleComp (NativeTablePort limbs reps))
  | .inl (.inl (.inl (.inl n))) => (NativeTablePort limbs reps).query (.inl n)
  | .inl (.inl (.inl (.inr msg))) => inner msg
  | .inl (.inl (.inr key)) =>
      (fun w => (toFieldWord.symm w).1) <$> (NativeTablePort limbs reps).query (.inr (.inl key))
  | .inl (.inr msg) => signer msg
  | .inr (.inl key) => bbsScalarView <$> (NativeTablePort limbs reps).query (.inr (.inr (.inr key)))
  | .inr (.inr key) => (NativeTablePort limbs reps).query (.inr (.inr (.inl key)))

/-- The simulator memoizes the completed word, including its private scalar
quotient or unused root suffix. Missing native scalar replies propagate as
an explicit refusal. -/
noncomputable def viaNative {limbs reps : Nat} {A : Type}
    (P : OracleComp (Signing.Table.Spec (Site limbs reps) Word48) A) :
    WordTable limbs reps → OracleComp (InnerDigestNative.Source limbs reps) (Option A) :=
  OracleComp.recOn (motive := fun _ => WordTable limbs reps → OracleComp (InnerDigestNative.Source limbs reps) (Option A))
    P (fun a _ => pure (some a)) fun t _ next cache => match t with
    | .inl n => do
      let a ← (InnerDigestNative.Source limbs reps).query (.inl (.inl (.inl (.inl n))))
      next a cache
    | .inr site =>
      match cache site with
      | some w => next w cache
      | none => do
        let w ← targetFromNative site
        match w with
        | some a => next a (Function.update cache site (some a))
        | none => pure none

private noncomputable def experiment {limbs reps : Nat} {A : Type}
    (inner : ByteArray → OracleComp (NativeTablePort limbs reps) BindingDigest)
    (signer : ByteArray → OracleComp (NativeTablePort limbs reps) (Option (Signing.Signature P256Scalar)))
    (P : OracleComp (InnerDigestNative.Source limbs reps) A) (cache : NativeTable limbs reps) :
    ProbComp A := Signing.Table.run (fun _ => $ᵗ FieldWord) (simulateQ (lowerNative inner signer) P) cache

private def Occupied {limbs reps : Nat} (physical : WordTable limbs reps) (native : NativeTable limbs reps) : Prop :=
  ∀ key w, native key = some w → ∃ site v, nativeSite key = some site ∧ physical site = some v

private theorem new_cell {limbs reps : Nat} {physical : WordTable limbs reps} {native : NativeTable limbs reps}
    (cover : Occupied physical native) {site : Site limbs reps} (freshSite : physical site = none)
    {key : NativeKey limbs reps} (uses : nativeCell site = some key) : native key = none := by
  cases cell : native key with
  | none => rfl
  | some w =>
    obtain ⟨prior,v,restored,held⟩ := cover key w cell
    rw [nativeSite_readback site key uses] at restored
    cases restored
    simp [freshSite] at held

private theorem occupy {limbs reps : Nat} {physical : WordTable limbs reps} {native : NativeTable limbs reps}
    (cover : Occupied physical native) (site : Site limbs reps) (word : Word48) :
    Occupied (Function.update physical site (some word)) native := by
  intro key w hw
  obtain ⟨prior,v,hr,held⟩ := cover key w hw
  by_cases same : prior = site
  · exact ⟨site,word,same ▸ hr,Function.update_self ..⟩
  · exact ⟨prior,v,hr,by simpa only [Function.update_of_ne same] using held⟩

private theorem occupyBoth {limbs reps : Nat} {physical : WordTable limbs reps} {native : NativeTable limbs reps}
    (cover : Occupied physical native) (site : Site limbs reps) (word : Word48)
    (key : NativeKey limbs reps) (uses : nativeCell site = some key) (w : FieldWord) :
    Occupied (Function.update physical site (some word)) (Function.update native key (some w)) := by
  intro k a hk
  by_cases same : k = key
  · subst k
    exact ⟨site,word,nativeSite_readback site key uses,Function.update_self ..⟩
  · exact occupy cover site word k a (by simpa only [Function.update_of_ne same] using hk)

variable {limbs reps : Nat}
variable (inner : ByteArray → OracleComp (NativeTablePort limbs reps) BindingDigest)
variable (signer : ByteArray → OracleComp (NativeTablePort limbs reps) (Option (Signing.Signature P256Scalar)))

private noncomputable def withState {A : Type} (P : OracleComp (InnerDigestNative.Source limbs reps) A)
    (c : NativeTable limbs reps) :=
  (simulateQ (Signing.Table.impl (fun _ : NativeKey limbs reps => $ᵗ FieldWord))
    (simulateQ (lowerNative inner signer) P)).run c

private theorem state_bind {A B : Type} (P : OracleComp (InnerDigestNative.Source limbs reps) A)
    (next : A → OracleComp (InnerDigestNative.Source limbs reps) B) (c : NativeTable limbs reps) :
    withState inner signer (P >>= next) c = (withState inner signer P c >>= fun z =>
      withState inner signer (next z.1) z.2) := by
  simp only [withState, simulateQ_bind, StateT.run_bind]

private theorem state_lift {A : Type} (P : ProbComp A) (c : NativeTable limbs reps) :
    withState inner signer (liftComp P (InnerDigestNative.Source limbs reps)) c = (fun a => (a,c)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure o => simp [withState]
  | query_bind n next ih =>
    rw [liftComp_bind, state_bind]
    have step : withState inner signer (liftComp (unifSpec.query n : ProbComp _) _) c =
        (fun a => (a,c)) <$> (unifSpec.query n : ProbComp _) := by
      rw [liftComp_liftM_query]
      change (simulateQ (Signing.Table.impl (fun _ : NativeKey limbs reps => $ᵗ FieldWord)) (simulateQ (lowerNative inner signer)
        (liftM ((InnerDigestNative.Source limbs reps).query (.inl (.inl (.inl (.inl n))))) :
          OracleComp (InnerDigestNative.Source limbs reps) (Fin (n+1))))).run c = _
      simp [lowerNative, Signing.Table.impl, StateT.run_lift]
    rw [step, bind_map_left, map_bind]
    exact bind_congr ih

private noncomputable def complete {limbs reps : Nat} : NativeRequest limbs reps → FieldWord → ProbComp (Option Word48)
  | .coins, _ => some <$> ($ᵗ Word48)
  | .scalar _, w => targetFromScalar (bbsScalarView w)
  | .root _, w => some <$> addSuffix (toFieldWord.symm w).1
  | .derive _, w => pure (some (toFieldWord.symm w))

private theorem complete_law (request : NativeRequest limbs reps) (key : NativeKey limbs reps)
    (used : request.cell = some key) :
    (($ᵗ FieldWord) >>= complete request) =ᵈ (some <$> ($ᵗ Word48)) := by
  cases request with
  | coins => cases used
  | scalar s =>
    change (($ᵗ FieldWord) >>= fun w => targetFromScalar (bbsScalarView w)) =ᵈ _
    simpa only [bind_map_left] using scalarSample_law
  | derive s =>
    change (($ᵗ FieldWord) >>= fun w => pure (some (toFieldWord.symm w))) =ᵈ _
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using EvalDistEq.map uniformWord some
  | root s =>
    have heads := uniform_projection_of_equiv toFieldWord.symm
    have he := EvalDistEq.bind_left heads (fun digest => some <$> addSuffix digest)
    rw [bind_map_left] at he
    exact he.trans (fresh_law (.root s))

private theorem state_miss (request : NativeRequest limbs reps) (key : NativeKey limbs reps)
    (used : request.cell = some key) (c : NativeTable limbs reps) (miss : c key = none) :
    withState inner signer request.fetch c = (($ᵗ FieldWord) >>= fun w =>
      (fun result => (result,Function.update c key (some w))) <$> complete request w) := by
  cases request with
  | coins => cases used
  | scalar s =>
    obtain rfl := Option.some.inj used
    rw [NativeRequest.fetch, state_bind]
    simp only [state_lift]
    have step : withState inner signer
        ((InnerDigestNative.Source limbs reps).query (.inr (.inl s)) : OracleComp (InnerDigestNative.Source limbs reps) Nat) c =
        (fun w => (bbsScalarView w,Function.update c (Sum.inr (.inr s)) (some w))) <$> ($ᵗ FieldWord) := by
      simp only [withState, simulateQ_spec_query, lowerNative, simulateQ_map, StateT.run_map]
      simp [Signing.Table.impl, StateT.run, miss, Functor.map_map]
      rfl
    rw [step, bind_map_left]
    rfl
  | root s =>
    obtain rfl := Option.some.inj used
    rw [NativeRequest.fetch, state_bind]
    simp only [state_lift]
    have step : withState inner signer
        ((InnerDigestNative.Source limbs reps).query (.inl (.inl (.inr s))) : OracleComp (InnerDigestNative.Source limbs reps) BindingDigest) c =
        (fun w => ((toFieldWord.symm w).1,Function.update c (Sum.inl s) (some w))) <$> ($ᵗ FieldWord) := by
      simp only [withState, simulateQ_spec_query, lowerNative, simulateQ_map, StateT.run_map]
      simp [Signing.Table.impl, StateT.run, miss, Functor.map_map]
      rfl
    rw [step, bind_map_left]
    rfl
  | derive s =>
    obtain rfl := Option.some.inj used
    rw [NativeRequest.fetch, state_bind]
    simp only [withState, simulateQ_spec_query, simulateQ_pure, lowerNative,
      Signing.Table.impl, miss, StateT.run, bind_map_left, complete, map_pure]
    rfl

private theorem state_private (request : NativeRequest limbs reps) (used : request.cell = none)
    (c : NativeTable limbs reps) :
    withState inner signer request.fetch c = (fun a => (a,c)) <$> (some <$> ($ᵗ Word48)) := by
  cases request with
  | coins => exact state_lift inner signer _ c
  | scalar _ | root _ | derive _ => cases used

private theorem experiment_bind {A B : Type} (P : OracleComp (InnerDigestNative.Source limbs reps) A)
    (next : A → OracleComp (InnerDigestNative.Source limbs reps) B) (c : NativeTable limbs reps) :
    experiment inner signer (P >>= next) c = (withState inner signer P c >>= fun z =>
      experiment inner signer (next z.1) z.2) := by
  change Prod.fst <$> withState _ _ (_ >>= _) _ = _
  rw [state_bind, map_bind]
  rfl

private theorem experiment_pure {A : Type} (a : A) (c : NativeTable limbs reps) :
    experiment inner signer (pure a) c = pure a := by simp [experiment, Signing.Table.run]

private abbrev External (limbs reps : Nat) := Signing.Table.Spec (Site limbs reps) Word48
private noncomputable def ideal {A : Type} (P : OracleComp (External limbs reps) A) (c : WordTable limbs reps) :=
  Signing.Table.run (fun _ => $ᵗ Word48) P c

private theorem simulate_miss {A : Type} (site : Site limbs reps) (next : Word48 →
    OracleComp (External limbs reps) A) (c : WordTable limbs reps) (nc : NativeTable limbs reps)
    (cover : Occupied c nc) (miss : c site = none)
    (ih : ∀ a c' n', Occupied c' n' →
      experiment inner signer (viaNative (next a) c') n' =ᵈ (some <$> ideal (next a) c')) :
    experiment inner signer (do
      let word ← targetFromNative site
      match word with
      | none => pure none
      | some a => viaNative (next a) (Function.update c site (some a))) nc =ᵈ
        (($ᵗ Word48) >>= fun a => some <$> ideal (next a) (Function.update c site (some a))) := by
  let k : Option Word48 → ProbComp (Option A)
    | none => pure none
    | some a => some <$> ideal (next a) (Function.update c site (some a))
  rw [experiment_bind]
  cases cell : nativeCell site with
  | none =>
    rw [targetFromNative, state_private inner signer _ cell, bind_map_left, bind_map_left]
    exact EvalDistEq.bind_congr_of_support _ fun a _ => ih _ _ _ (occupy cover site a)
  | some key =>
    rw [targetFromNative, state_miss inner signer _ key cell nc (new_cell cover miss cell), bind_assoc]
    refine EvalDistEq.trans ?_ (show (($ᵗ FieldWord) >>= fun w => complete (requestFor site) w >>= k) =ᵈ _ by
      rw [← bind_assoc]
      have h := EvalDistEq.bind_left (complete_law (requestFor site) key cell) k
      simpa only [bind_map_left] using h)
    refine EvalDistEq.bind_congr_of_support _ (fun seed _ => ?_)
    rw [bind_map_left]
    refine EvalDistEq.bind_congr_of_support _ (fun word _ => ?_)
    cases word with
    | none => rw [experiment_pure]
    | some a => exact ih _ _ _ (occupyBoth cover site a key cell seed)

private theorem viaNative_fromCache {A : Type} (P : OracleComp (External limbs reps) A)
    (c : WordTable limbs reps) (nc : NativeTable limbs reps) (cover : Occupied c nc) :
    experiment inner signer (viaNative P c) nc =ᵈ (some <$> ideal P c) := by
  induction P using OracleComp.inductionOn generalizing c nc with
  | pure o =>
    change experiment _ _ (pure (some o)) _ =ᵈ _
    simp [experiment_pure, ideal, Signing.Table.run]
  | query_bind t next ih =>
    cases t with
    | inl n =>
      change experiment inner signer
        (((InnerDigestNative.Source limbs reps).query (.inl (.inl (.inl (.inl n)))) :
          OracleComp (InnerDigestNative.Source limbs reps) (Fin (n+1))) >>= fun a => viaNative (next a) c) nc =ᵈ _
      rw [experiment_bind]
      have coin := state_lift inner signer (unifSpec.query n : ProbComp _) nc
      change withState inner signer (liftM ((InnerDigestNative.Source limbs reps).query (.inl (.inl (.inl (.inl n)))))) nc = _ at coin
      rw [coin, bind_map_left]
      have idealCoin : ideal ((liftM ((External limbs reps).query (.inl n)) : OracleComp (External limbs reps) (Fin (n+1))) >>= next) c =
          ((unifSpec.query n : ProbComp _) >>= fun a => ideal (next a) c) := by
        simp only [ideal, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
        simp [Signing.Table.impl, StateT.run_lift, bind_map_left]
      rw [idealCoin, map_bind]
      exact EvalDistEq.bind_congr_of_support _ fun a _ => ih a _ _ cover
    | inr site =>
      cases hit : c site with
      | some w =>
        have he : viaNative ((liftM ((External limbs reps).query (.inr site)) : OracleComp (External limbs reps) Word48) >>= next) c = viaNative (next w) c := by
          change (match c site with | some u => viaNative (next u) c | none => _) = _
          rw [hit]
        have hi : ideal ((liftM ((External limbs reps).query (.inr site)) : OracleComp (External limbs reps) Word48) >>= next) c = ideal (next w) c := by
          simp only [ideal, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          simp [Signing.Table.impl, StateT.run, hit]
        rw [he,hi]
        exact ih w _ _ cover
      | none =>
        have he : viaNative ((liftM ((External limbs reps).query (.inr site)) : OracleComp (External limbs reps) Word48) >>= next) c = (do
            let word ← targetFromNative site
            match word with | none => pure none | some a => viaNative (next a) (Function.update c site (some a))) := by
          change (match c site with | some u => viaNative (next u) c | none => _) = _
          rw [hit]
          apply bind_congr
          rintro (_ | w) <;> rfl
        have hi : ideal ((liftM ((External limbs reps).query (.inr site)) : OracleComp (External limbs reps) Word48) >>= next) c =
            (($ᵗ Word48) >>= fun w => ideal (next w) (Function.update c site (some w))) := by
          simp only [ideal, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
          simp [Signing.Table.impl, StateT.run, hit, bind_map_left]
          rfl
        rw [he,hi,map_bind]
        exact simulate_miss inner signer site next c nc cover hit ih

/-- The native implementation and the ideal joint targets have the same law
for an adaptive caller, including repeated public reads. The native memo
table and the completed-word table are initially empty. -/
theorem viaNative_lazy {A : Type} (P : OracleComp (Signing.Table.Spec (Site limbs reps) Word48) A) :
    Signing.Table.run (fun _ => $ᵗ FieldWord)
        (simulateQ (lowerNative inner signer) (viaNative P (fun _ => none))) (fun _ => none) =ᵈ
      (some <$> Signing.Table.run (fun _ => $ᵗ Word48) P (fun _ => none)) := by
  apply viaNative_fromCache inner signer
  intro _ _ he
  contradiction

/-- Every event on a raw SHA client can be transported in both directions
through independently memoized native binding, scalar and derivation
challenges. Public reads, duplicates, and input-dependent first visits are
part of the raw program. The native sampler adds no statistical loss. -/
theorem publicSha_nativeTargets (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) (q : Nat) (budget : IsQueryBoundP P rawShaQuery q) (initial : Cache)
    (keys : Finset ByteArray) (covered : Covers keys initial) (event : A → Prop) :
    let physical := Pr{let x ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[event x]
    let native := Signing.Table.run (fun _ => $ᵗ FieldWord) (simulateQ (lowerNative inner signer)
      (viaNative (jointClient limbs reps P initial) (fun _ => none))) (fun _ => none)
    let scored := Pr{let y ← native}[∃ z, y = some z ∧ ∃ x, z.1 = some x ∧ event x]
    let loss := (q : ENNReal) * stageLoss (keys.card + 4*q) 0
    physical ≤ scored + loss ∧ scored ≤ physical + loss := by
  dsimp only
  rw [(viaNative_lazy inner signer (jointClient limbs reps P initial)).prEvent_eq, prEvent_map]
  simpa only [Option.some.injEq, exists_eq_left'] using publicSha_jointTargets fits P q budget initial keys covered event

end DeviceBinding.SharedShaReplay.JointRouter
