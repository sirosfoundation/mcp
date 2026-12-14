-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointRetabling

open OracleComp OracleSpec ENNReal Rewinding Star

namespace DeviceBinding.PublicRounds

variable {W A : Type} [Fintype W] [DecidableEq W] {n m : ℕ}
    (T U : (Fin n → W) → A) (acc : (Fin n → W) → A → Bool)
    (idx : Fin m → A → Option (Fin n)) (ver : Fin m → A → W → Bool)

omit [Fintype W] [DecidableEq W] in
private theorem until_same {Q R B : Type} (f g : Q → R)
    {k : ℕ} (rounds : Fin k → OracleComp (unifSpec + rerunSpec Q R) (Option B))
    (same : ∀ i count, (simulateQ (coins (S := ℕ) + counted f) (rounds i)).run count =
      (simulateQ (coins (S := ℕ) + counted g) (rounds i)).run count) (start : ℕ) :
    (simulateQ (coins (S := ℕ) + counted f) (untilFail rounds)).run start =
      (simulateQ (coins (S := ℕ) + counted g) (untilFail rounds)).run start := by
  induction k generalizing start with
  | zero => simp [untilFail]
  | succ k ih =>
    rw [run_untilFail_succ,run_untilFail_succ,same]
    refine bind_congr fun z => ?_
    cases z with
    | mk r count =>
      cases r with
      | none => rfl
      | some x =>
        rw [ih (fun i => rounds i.succ) (fun i => same i.succ)]

/-- The full counted computation depends only on the centre and the
single-coordinate alternatives selected at that centre. This includes
all failed attempts and exhaustion of any pool. -/
theorem afterRun_congr (c : Fin n → W) (orig : T c = U c)
    (same : ∀ i j, idx i (T c) = some j → ∀ w,
      T (Function.update c j w) = U (Function.update c j w)) :
    afterRun T acc idx ver c = afterRun U acc idx ver c := by
  unfold afterRun
  rw [← orig]
  split
  · apply until_same
    intro i count
    unfold roundAt
    cases pos : idx i (T c) with
    | none => simp
    | some j =>
      have key : witness T idx ver i c j = witness U idx ver i c j := by
        funext w
        unfold witness
        rw [same i j pos w]
      have good : goodX T idx ver i c j = goodX U idx ver i c j := by
        funext w
        rw [goodX,goodX,key]
      simp only [poolRound_counted,good,key]
  · rfl


/-- Transform the output only, leaving failures and the exact counter intact. -/
def mapCount {X Y : Type} (p : X → Y) (r : Option X × ℕ) : Option Y × ℕ :=
  (r.1.map p,r.2)

private theorem until_map {Q R S X Y : Type} (f : Q → R) (g : Q → S) (p : X → Y)
    {k : ℕ} (a : Fin k → OracleComp (unifSpec + rerunSpec Q R) (Option X))
    (b : Fin k → OracleComp (unifSpec + rerunSpec Q S) (Option Y))
    (same : ∀ i count, mapCount p <$> (simulateQ (coins (S := ℕ) + counted f) (a i)).run count =
      (simulateQ (coins (S := ℕ) + counted g) (b i)).run count) (start : ℕ) :
    mapCount (fun t i => p (t i)) <$>
        (simulateQ (coins (S := ℕ) + counted f) (untilFail a)).run start =
      (simulateQ (coins (S := ℕ) + counted g) (untilFail b)).run start := by
  induction k generalizing start with
  | zero =>
    simp [untilFail,mapCount]
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    rw [run_untilFail_succ,map_bind,run_untilFail_succ,← same 0 start,bind_map_left]
    refine bind_congr fun z => ?_
    rcases z with ⟨_ | x, count⟩
    · simp [mapCount]
    · simp only [mapCount,Option.map_some]
      rw [← ih (fun i => a i.succ) (fun i => b i.succ) (fun i => same i.succ) count,
        Functor.map_map,Functor.map_map]
      congr 1
      funext y
      rcases y with ⟨_ | r,k'⟩
      · rfl
      · simp only [mapCount,Option.map_some,Prod.mk.injEq,Option.some.injEq,
          and_true]
        funext i
        cases i using Fin.cases <;> simp

/-- Keep each replacement digest and project only the corresponding reply. -/
def projectSiblings {B : Type} (p : A → B) (rs : Siblings m W A) : Siblings m W B :=
  fun i => ((rs i).1,p (rs i).2)

/-- The indices and verifiers need only agree on actual runs. In
particular, the two total selectors may differ away from their images. -/
theorem afterRun_project {B : Type} (p : A → B) (other : Fin m → B → Option (Fin n))
    (score : B → Bool) (c : Fin n → W)
    (indices : ∀ i t, idx i (T t) = other i (p (T t))) :
    mapCount (projectSiblings p) <$>
        afterRun T (fun _ x => score (p x)) idx (fun _ x _ => score (p x)) c =
      afterRun (p ∘ T) (fun _ => score) other (fun _ y _ => score y) c := by
  unfold afterRun
  simp only [Function.comp_apply]
  split
  · apply until_map T (p ∘ T) (fun r : W × A => (r.1,p r.2))
    intro i count
    unfold roundAt
    rw [indices]
    cases other i (p (T c)) with
    | none => simp [mapCount]
    | some j =>
      let left := witness T idx (fun _ x _ => score (p x)) i c j
      let right := witness (p ∘ T) other (fun _ y _ => score y) i c j
      let push := fun r : W × A => (r.1,p r.2)
      have key (w : W) : right w = (left w).map push := by
        unfold right left witness
        rw [indices]
        simp only [Function.comp_apply]
        split <;> rfl
      have good : goodX (p ∘ T) other (fun _ y _ => score y) i c j =
          goodX T idx (fun _ x _ => score (p x)) i c j := by
        funext w
        change (right w).isSome = (left w).isSome
        rw [key,Option.isSome_map]
      simp only [poolRound_counted,good,Functor.map_map]
      congr 1
      funext d
      change ((d.filterMap left).head?.map push, count + d.length) =
        ((d.filterMap right).head?, count + d.length)
      rw [← List.head?_map,List.map_filterMap]
      rw [show right = (fun w => (left w).map push) from funext key]
  · simp [mapCount]

end DeviceBinding.PublicRounds

namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

variable {A : Type} {B : A → Type} (pre : OracleComp RawSHA A)
    (post : (x : A) → OracleComp RawSHA (B x))
variable {d n : ℕ} (C : Cover d) (number : Coordinate d ≃ Fin n) (outside : PublicSHA)
variable (msg : Saved B → Fin 3 → ByteArray) (dev : Saved B → DeviceFrame)
    (sel : Selection C outside dev) (score : Saved B → Bool)

local notation "Full" => (fun c : Words n => run (both pre post) (PublicFour.sha C number outside c))
local notation "Choose" => PublicRounds.atIndex (pick C number outside msg dev sel)
local notation "Try(" f "," c ")" => PublicRounds.afterRun f (fun _ => score) Choose
  (fun _ a _ => score a) c

private theorem update_chosen (c : Words n) (a : Saved B) (i : Fin 4) (w : BindingDigest) :
    let H := PublicFour.sha C number outside c
    PublicFour.sha C number outside (Function.update c (pick C number outside msg dev sel a i) w) =
      Function.update H (pivot H msg dev a i) w := by
  intro H
  rw [PublicFour.update]
  unfold H
  cases i using Fin.lastCases with
  | last =>
    rw [pivot, Fin.snoc_last, device_address C number outside msg dev sel a c]
  | cast j =>
    rw [pivot, Fin.snoc_castSucc, scalar_address C number outside msg dev sel a j c]

/-- All four physical slots. At a fresh centre the same recorded prefix
can be reused in every proposed alternative. Neither the order of the
trials nor the returned counter is changed. -/
theorem afterRun_resume (c : Words n) :
    let H := PublicFour.sha C number outside c
    let a := Full c
    NoPrior H msg dev a →
      Try(Full,c) = Try((fun t => (⟨a.1,a.2.1,run (post a.1)
        (PublicFour.sha C number outside t)⟩ : Saved B)),c) := by
  intro H a fresh
  apply PublicRounds.afterRun_congr
  · dsimp only [a]
    rw [both_exact]
  · intro i j pos w
    change some (pick C number outside msg dev sel a i) = some j at pos
    cases Option.some.inj pos
    rw [update_chosen C number outside msg dev sel c a i w]
    exact (resume_at pre post H a rfl _ w (fresh i)).2.2

/-- Preserve the whole caller state (including the signed record for the
joint client) and the post-nonce output. Omit only the auxiliary SHA
trace, which can include private lookups inside admitted signing calls. -/
def withoutTrace (z : Saved B) : Sigma B := ⟨z.1,z.2.2⟩

/-- A public index lookup needs no totalisation using the image of
the issuer program. Repeated raw addresses use the same coordinate. -/
def publicIndex {O : Type} (payload : O → Fin 3 → ByteArray) (frame : O → DeviceFrame)
    (i : Fin 4) (y : O) : Option (Fin n) :=
  locate C number (pivot outside payload frame y i)

variable (payload : Sigma B → Fin 3 → ByteArray) (frame : Sigma B → DeviceFrame)
    (accept : Sigma B → Bool)

local notation "Payload" => (payload ∘ withoutTrace)
local notation "Device" => selected (both pre post) (frame ∘ withoutTrace)
local notation "Index" => publicIndex C number outside payload frame

/-- For every real table, the selector using the auxiliary reachability
construction and the direct public address lookup agree. -/
theorem publicIndex_run (s : Selection C outside Device) (i : Fin 4) (t : Words n) :
    PublicRounds.atIndex (pick C number outside Payload Device s) i (Full t) =
      Index i (withoutTrace (Full t)) := by
  symm
  apply (located C number _ _).mpr
  cases i using Fin.lastCases with
  | last =>
    rw [pivot, Fin.snoc_last, pick, Fin.snoc_last, at_number]
    change _ = C.root (s.rootIndex (Full t))
    rw [s.covers,selected_run]
    rfl
  | cast j =>
    rw [pivot, Fin.snoc_castSucc, pick, Fin.snoc_castSucc, at_number]
    rfl

/-- The trace-free post-nonce program. Its sole phase-one input is the
state returned to the caller. -/
def publicPost (x : A) (t : Words n) : Sigma B :=
  ⟨x,run (post x) (PublicFour.sha C number outside t)⟩

/-- The actual projected counted search and a public search from the
original phase-one state are equal when no selected cell was queried in
the original prefix. The right side needs neither the trace nor a way to
rerun the issuer. The condition is a proof premise, never a search test. -/
theorem afterRun_public (s : Selection C outside Device) (c : Words n) :
    let H := PublicFour.sha C number outside c
    let a := Full c
    NoPrior H Payload Device a →
    PublicRounds.mapCount (PublicRounds.projectSiblings withoutTrace) <$>
        PublicRounds.afterRun Full (fun _ z => accept (withoutTrace z))
          (PublicRounds.atIndex (pick C number outside Payload Device s))
          (fun _ z _ => accept (withoutTrace z)) c =
      PublicRounds.afterRun (publicPost post C number outside a.1) (fun _ => accept)
        Index (fun _ y _ => accept y) c := by
  intro H a fresh
  have indices := publicIndex_run pre post C number outside payload frame s
  rw [PublicRounds.afterRun_project Full _ withoutTrace Index accept c indices]
  apply PublicRounds.afterRun_congr
  · dsimp only [a,Function.comp_apply,withoutTrace,publicPost]
    rw [both_exact]
  · intro i j pos w
    change Index i (withoutTrace (Full c)) = some j at pos
    rw [← indices] at pos
    change some (pick C number outside Payload Device s a i) = some j at pos
    cases Option.some.inj pos
    dsimp only [Function.comp_apply,publicPost]
    rw [update_chosen C number outside Payload Device s c a i w]
    exact congrArg withoutTrace (resume_at pre post H a rfl _ w (fresh i)).2.2

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
