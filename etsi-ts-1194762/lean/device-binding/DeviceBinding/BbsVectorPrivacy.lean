-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitWirePrivacy

/-! # The NP-2 core with all committed signed messages

The primary response vector is shared across the BBS linear relation and
every committed-message equation. This module proves exact fixed-challenge
privacy for the full announcement vector and response-abort signal. -/

namespace DeviceBinding.BbsVectorPrivacy

open OracleComp OracleSpec

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
variable {hidden count : Nat}

abbrev Nonzero (A : Type) [Zero A] := {a : A // a ≠ 0}

/-- `Bv` accounts for the domain and already disclosed messages. The committed
indices point into the same hidden-message vector used by the BBS relation. -/
structure Statement (F G G₂ : Type) (hidden count : Nat) where
  Bv : G
  generators : Fin hidden → G
  pedersen : Socket.PedGens G
  commitments : Fin count → G
  indices : Fin count → Fin hidden
  bp₂ : G₂
  pk : G₂

structure Witness (F G : Type) (hidden count : Nat) where
  A : G
  e : F
  messages : Fin hidden → F
  openings : Fin count → F

private def hiddenSum (s : Statement F G G₂ hidden count) (m : Fin hidden → F) : G :=
  ∑ j, m j • s.generators j

def signedPoint (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) : G :=
  s.Bv + hiddenSum s w.messages

/-- Inputs admitted by the signature and public key validation. -/
structure Issued (s : Statement F G G₂ hidden count) (x : F) (w : Witness F G hidden count) : Prop where
  A_nonzero : w.A ≠ 0
  e_nonzero : w.e ≠ 0
  x_nonzero : x ≠ 0
  signed_nonzero : signedPoint s w ≠ 0
  signature : (x + w.e) • w.A = signedPoint s w
  issuer : x • s.bp₂ = s.pk

/-- The issued signature and the openings of all original committed indices. -/
structure Related (s : Statement F G G₂ hidden count) (x : F) (w : Witness F G hidden count) : Prop
    extends Issued s x w where
  opens : ∀ b, Socket.Opens s.pedersen (s.commitments b) (w.messages (s.indices b), w.openings b)

/-- Three scalar masks, one per hidden message and one per commitment. -/
abbrev Masks (F : Type) (hidden count : Nat) := F × F × F × (Fin hidden → F) × (Fin count → F)

structure Announcements (G : Type) (count : Nat) where
  Abar : G
  Bbar : G
  D : G
  T₁ : G
  T₂ : G
  openings : Fin count → G

private abbrev Randomizers (F : Type) [Zero F] := Nonzero F × Nonzero F
private abbrev Points (G : Type) [Zero G] := Nonzero G × Nonzero G

private def randomized (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (r : Randomizers F) : G × G := ((r.1.val * r.2.val) • w.A, r.2.val • signedPoint s w)

/-- `ProofInit` uses the very same hidden-message masks in every committed
position and in the main BBS first message. -/
def first (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (r : Randomizers F) (mask : Masks F hidden count) : Announcements G count :=
  let (Abar, D) := randomized s w r
  ⟨Abar, r.1.val • D - w.e • Abar, D, mask.1 • Abar + mask.2.1 • D,
    mask.2.2.1 • D + hiddenSum s mask.2.2.2.1,
    fun j => mask.2.2.2.1 (s.indices j) • s.pedersen.Y0 + mask.2.2.2.2 j • s.pedersen.Y1⟩

private def offsets (w : Witness F G hidden count) (r : Randomizers F) (c : F) : Masks F hidden count :=
  ⟨w.e * c, -(r.1.val * c), -(r.2.val⁻¹ * c), fun j => w.messages j * c, fun j => w.openings j * c⟩

/-- `ProofFinalize` adds the challenge-weighted witness to each mask. -/
def respond (w : Witness F G hidden count) (r : Randomizers F) (c : F) (mask : Masks F hidden count) :
    Masks F hidden count := mask + offsets w r c

/-- `ProofVerifyInit` reconstructs every commitment mask in the original
order using the same core challenge. -/
def recoverFirst (s : Statement F G G₂ hidden count) (Abar Bbar D : G) (c : F)
    (z : Masks F hidden count) : Announcements G count :=
  ⟨Abar, Bbar, D, c • Bbar + z.1 • Abar + z.2.1 • D, c • s.Bv + z.2.2.1 • D + hiddenSum s z.2.2.2.1,
    fun j => z.2.2.2.1 (s.indices j) • s.pedersen.Y0 + z.2.2.2.2 j • s.pedersen.Y1 - c • s.commitments j⟩

private theorem bbar_eq (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (x : F)
    (h : Related s x w) (r : Randomizers F) : r.1.val • (randomized s w r).2 - w.e • (randomized s w r).1 =
      x • (randomized s w r).1 := by
  simp only [randomized, ← h.signature]
  module

/-- Exact first-message reconstruction, including every commitment equation.
The equation holds even on the post-challenge abort path. -/
theorem recoverFirst_respond (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (x : F)
    (h : Related s x w) (r : Randomizers F) (c : F) (mask : Masks F hidden count) :
    recoverFirst s (randomized s w r).1 (x • (randomized s w r).1) (randomized s w r).2 c
      (respond w r c mask) = first s w r mask := by
  rw [← bbar_eq s w x h r]
  unfold recoverFirst first
  congr 1
  · simp only [randomized, respond, offsets, Prod.fst_add, Prod.snd_add]
    module
  · have hs : hiddenSum s (respond w r c mask).2.2.2.1 = hiddenSum s mask.2.2.2.1 + c • hiddenSum s w.messages := by
      simp only [hiddenSum, respond, offsets, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        add_smul, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    have hd : (r.2.val⁻¹ * c) • (randomized s w r).2 = c • signedPoint s w := by
      rw [mul_comm, mul_smul]
      simp only [randomized, smul_smul, inv_mul_cancel₀ r.2.property, one_smul]
    let D := (randomized s w r).2
    change c • s.Bv + (respond w r c mask).2.2.1 • D + hiddenSum s (respond w r c mask).2.2.2.1 =
      mask.2.2.1 • D + hiddenSum s mask.2.2.2.1
    change (r.2.val⁻¹ * c) • D = c • signedPoint s w at hd
    rw [hs]
    simp only [respond, offsets, Prod.fst_add, Prod.snd_add, add_smul, neg_smul, hd, signedPoint, smul_add]
    abel
  · funext j
    have hj := h.opens j
    change s.commitments j = w.messages (s.indices j) • s.pedersen.Y0 + w.openings j • s.pedersen.Y1 at hj
    simp only [respond, offsets, Prod.fst_add, Prod.snd_add, Pi.add_apply, hj]
    module

/-- The nonzero checks after the challenge. The first message still occurs
in the oracle trace if these checks reject. -/
def ValidResponse (s : Statement F G G₂ hidden count) (a : Announcements G count) (c : F)
    (z : Masks F hidden count) : Prop :=
  a.Abar ≠ 0 ∧ a.Bbar ≠ 0 ∧ a.D ≠ 0 ∧ (∀ j, s.commitments j ≠ 0) ∧ c ≠ 0 ∧
  z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2.1 ≠ 0 ∧ (∀ j, z.2.2.2.1 j ≠ 0) ∧ (∀ j, z.2.2.2.2 j ≠ 0)

private noncomputable def record (s : Statement F G G₂ hidden count) (c : F)
    (a : Announcements G count) (z : Masks F hidden count) : Announcements G count × Option (Masks F hidden count) := by
  classical
  exact (a, if ValidResponse s a c z then some z else none)

private noncomputable def scalarPoint (b : Nonzero G)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val)) : Nonzero F ≃ Nonzero G :=
  Equiv.subtypeEquiv (Equiv.ofBijective (fun r => r • b.val) (cyclic b)) (fun r => by
    change (r : F) ≠ 0 ↔ r • b.val ≠ 0
    constructor
    · intro hr; exact smul_ne_zero hr b.property
    · intro h hr; exact h (by simp [hr]))

private noncomputable def productRandomizers : Randomizers F ≃ Randomizers F where
  toFun r := (⟨r.1.val * r.2.val, mul_ne_zero r.1.property r.2.property⟩, r.2)
  invFun r := (⟨r.1.val / r.2.val, div_ne_zero r.1.property r.2.property⟩, r.2)
  left_inv r := Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ r.2.property)) rfl
  right_inv r := Prod.ext (Subtype.ext (div_mul_cancel₀ _ r.2.property)) rfl

private noncomputable def pointsEquiv (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (x : F) (h : Related s x w) (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val)) :
    Randomizers F ≃ Points G :=
  productRandomizers.trans <| Equiv.prodCongr (scalarPoint ⟨w.A, h.A_nonzero⟩ cyclic)
    (scalarPoint ⟨signedPoint s w, h.signed_nonzero⟩ cyclic)

section Draw

variable [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

/-- Fixed-candidate law on the honest nonzero-randomizer branch. -/
noncomputable def localReal (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (c : F) :
    ProbComp (Announcements G count × Option (Masks F hidden count)) := do
  let r ← $ᵗ (Randomizers F)
  let mask ← $ᵗ (Masks F hidden count)
  pure (record s c (first s w r mask) (respond w r c mask))

private noncomputable def candidateSim (s : Statement F G G₂ hidden count) (x c : F) (pt : Points G) :
    ProbComp (Announcements G count × Option (Masks F hidden count)) :=
  (fun z => record s c (recoverFirst s pt.1.val (x • pt.1.val) pt.2.val c z) z) <$> ($ᵗ (Masks F hidden count))

/-- With the issuer exponent, sample randomized points and responses, then
reconstruct all the BBS first messages from public inputs. -/
noncomputable def localSim (s : Statement F G G₂ hidden count) (x c : F) :
    ProbComp (Announcements G count × Option (Masks F hidden count)) :=
  ($ᵗ (Points G)) >>= candidateSim s x c

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem onRandomizers_eq_sim (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (x c : F) (h : Related s x w) (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val))
    (r : Randomizers F) :
    ((fun mask => record s c (first s w r mask) (respond w r c mask)) <$> ($ᵗ (Masks F hidden count))) =ᵈ
      candidateSim s x c (pointsEquiv s w x h cyclic r) := by
  let points := pointsEquiv s w x h cyclic
  let applyRecord z := record s c (recoverFirst s (points r).1.val (x • (points r).1.val) (points r).2.val c z) z
  have hm := SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addRight (offsets w r c)).bijective
  have he := hm.map applyRecord
  rw [Functor.map_map] at he
  have hTag (mask : Masks F hidden count) : applyRecord ((Equiv.addRight (offsets w r c)) mask) =
      record s c (first s w r mask) (respond w r c mask) := by
    change record s c (recoverFirst s (randomized s w r).1 (x • (randomized s w r).1)
      (randomized s w r).2 c (respond w r c mask)) (respond w r c mask) = _
    rw [recoverFirst_respond s w x h r c mask]
  simp only [hTag] at he
  exact he

/-- Full-vector NP-2 fixed-challenge equality, retaining the exact response
abort and the corresponding first-message vector. -/
theorem localReal_sim (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (x c : F) (h : Related s x w)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val)) :
    localReal s w c =ᵈ localSim s x c := by
  let points := pointsEquiv s w x h cyclic
  have hpoints := (SampleableType.map_uniformSample_evalDistEq_of_bijective points.bijective).bind_left (candidateSim s x c)
  rw [bind_map_left] at hpoints
  unfold localReal localSim
  refine (EvalDistEq.rfl.bind fun r => ?_).trans hpoints
  let tag mask := record s c (first s w r mask) (respond w r c mask)
  change (($ᵗ (Masks F hidden count)) >>= pure ∘ tag) =ᵈ _
  rw [← map_eq_bind_pure_comp]
  exact onRandomizers_eq_sim s w x c h cyclic r

/-- The prehash check uses two original full-field scalars. -/
private noncomputable def nonzeroPair (r : F × F) : Option (Randomizers F) := by
  classical
  exact if h : r.1 ≠ 0 ∧ r.2 ≠ 0 then some (⟨r.1, h.1⟩, ⟨r.2, h.2⟩) else none

private def forgetNonzero (r : Randomizers F) : F × F := (r.1.val, r.2.val)

omit [SampleableType F] [SampleableType (Nonzero F)] in
@[simp] private theorem nonzeroPair_forget (r : Randomizers F) : nonzeroPair (forgetNonzero r) = some r := by
  simp [nonzeroPair, forgetNonzero, r.1.property, r.2.property]

omit [SampleableType F] [SampleableType (Nonzero F)] in
private theorem forget_of_nonzeroPair {r : F × F} {q : Randomizers F} (h : nonzeroPair r = some q) :
    forgetNonzero q = r := by
  unfold nonzeroPair at h
  split at h
  · cases h
    rfl
  · cases h

/-- Extend a permutation of the eligible rectangle to all scalar pairs by
fixing each prehash abort pair. -/
private noncomputable def permuteRaw (e : Randomizers F ≃ Randomizers F) : F × F ≃ F × F where
  toFun r := ((nonzeroPair r).map (forgetNonzero ∘ e)).getD r
  invFun r := ((nonzeroPair r).map (forgetNonzero ∘ e.symm)).getD r
  left_inv r := by
    cases h : nonzeroPair r with
    | none => simp [h]
    | some q => simpa [h] using forget_of_nonzeroPair h
  right_inv r := by
    cases h : nonzeroPair r with
    | none => simp [h]
    | some q => simpa [h] using forget_of_nonzeroPair h

private abbrev CommitState (F : Type) [Zero F] (hidden count : Nat) := Option (Randomizers F × Masks F hidden count)

private noncomputable def rawCommitAt (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (r : F × F) : ProbComp (Option (Announcements G count) × CommitState F hidden count) :=
  match nonzeroPair r with
  | none => pure (none, none)
  | some q => (fun mask => (some (first s w q mask), some (q, mask))) <$> ($ᵗ (Masks F hidden count))

private noncomputable def rawCommit (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) :
    ProbComp (Option (Announcements G count) × CommitState F hidden count) :=
  ($ᵗ (F × F)) >>= rawCommitAt s w

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Drawing all attempt masks before the prehash check has exactly the same
law, with no oracle call or exposed mask on the rejected branch. -/
theorem rawCommit_eager_eq (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) :
    rawCommit s w =ᵈ (($ᵗ (F × F)) >>= fun r =>
      (fun mask : Masks F hidden count => match nonzeroPair r with
        | none => (none, none)
        | some q => (some (first s w q mask), some (q, mask))) <$> ($ᵗ (Masks F hidden count))) := by
  unfold rawCommit
  refine EvalDistEq.rfl.bind fun r => ?_
  unfold rawCommitAt
  cases h : nonzeroPair r with
  | none => exact (OracleComp.EvalDistEq.map_const _ _).symm
  | some q => exact EvalDistEq.rfl

private noncomputable def rawRespond (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (state : CommitState F hidden count) (c : F) : ProbComp (Option (Masks F hidden count)) :=
  match state with
  | none => pure none
  | some (r, mask) => pure (record s c (first s w r mask) (respond w r c mask)).2

/-- One complete raw attempt, before the challenge is substituted with a
lookup on its first message. `none` as first message means no query. -/
noncomputable def rawAttemptAt (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (c : F) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) := do
  let (a, state) ← rawCommit s w
  let z ← rawRespond s w state c
  pure (a, z)

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- The first message and response at one fixed challenge and raw tape. -/
noncomputable def rawAttemptAtTape (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (c : F) (t : (F × F) × Masks F hidden count) :
    Option (Announcements G count) × Option (Masks F hidden count) := by
  classical
  exact if ok : t.1.1 ≠ 0 ∧ t.1.2 ≠ 0 then
    let q : Randomizers F := (⟨t.1.1, ok.1⟩, ⟨t.1.2, ok.2⟩)
    let a := first s w q t.2
    let z := respond w q c t.2
    (some a, if ValidResponse s a c z then some z else none)
  else (none, none)

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Eagerly sampled masks have no effect when a raw randomizer is zero. -/
theorem rawAttemptAt_eager_eq (s : Statement F G G₂ hidden count) (w : Witness F G hidden count) (c : F) :
    rawAttemptAt s w c =ᵈ (rawAttemptAtTape s w c <$> ($ᵗ ((F × F) × Masks F hidden count))) := by
  classical
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [rawAttemptAt, rawCommit, map_bind, map_pure, bind_assoc]
  refine EvalDistEq.rfl.bind fun r => ?_
  by_cases ok : r.1 ≠ 0 ∧ r.2 ≠ 0
  · simp only [rawAttemptAtTape, rawCommitAt, nonzeroPair, dite_eq_left ok, bind_map_left, rawRespond, pure_bind, record]
    rfl
  · simp only [rawAttemptAtTape, rawCommitAt, nonzeroPair, dite_eq_right ok, pure_bind, rawRespond]
    exact (EvalDistEq.bind_const _ _).symm

private def basePoints (base : Nonzero G) (r : Randomizers F) : Points G :=
  (⟨r.1.val • base.val, smul_ne_zero r.1.property base.property⟩,
    ⟨r.2.val • base.val, smul_ne_zero r.2.property base.property⟩)

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Sample the prehash abort exactly using two raw field draws. On the other
branch, use independent nonzero multiples of a public base to sample the
randomized points and reconstruct every announcement at the given challenge. -/
noncomputable def rawLocalSim (s : Statement F G G₂ hidden count) (base : Nonzero G) (x c : F) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) :=
  ($ᵗ (F × F)) >>= fun r =>
    match nonzeroPair r with
    | none => pure (none, none)
    | some q => (fun a => (some a.1, a.2)) <$> candidateSim s x c (basePoints base q)

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- The full-vector response simulator retains the exact prehash abort and
the first message on every posthash abort. Sampling the public base multiples
uses only raw field draws. -/
theorem rawAttemptAt_sim (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (base : Nonzero G) (x c : F) (h : Related s x w)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val)) :
    rawAttemptAt s w c =ᵈ rawLocalSim s base x c := by
  let points := pointsEquiv s w x h cyclic
  let canonical : Randomizers F ≃ Points G :=
    Equiv.prodCongr (scalarPoint base cyclic) (scalarPoint base cyclic)
  let swap := points.trans canonical.symm
  let tail (r : F × F) : ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) :=
    match nonzeroPair r with
    | none => pure (none, none)
    | some q => (fun a => (some a.1, a.2)) <$> candidateSim s x c (basePoints base q)
  have hr := (SampleableType.map_uniformSample_evalDistEq_of_bijective (permuteRaw swap).bijective).bind_left tail
  rw [bind_map_left] at hr
  unfold rawAttemptAt rawCommit
  simp only [bind_assoc]
  refine (EvalDistEq.rfl.bind fun r => ?_).trans hr
  change (rawCommitAt s w r >>= fun a =>
    rawRespond s w a.2 c >>= fun z => pure (a.1, z)) =ᵈ tail (permuteRaw swap r)
  cases ht : nonzeroPair r with
  | none => simp [tail, rawCommitAt, rawRespond, permuteRaw, ht]
  | some q =>
    change (rawCommitAt s w r >>= fun a =>
      rawRespond s w a.2 c >>= fun z => pure (a.1, z)) =ᵈ
        tail (((nonzeroPair r).map (forgetNonzero ∘ swap)).getD r)
    rw [ht, Option.map_some, Option.getD_some]
    unfold rawCommitAt tail
    rw [ht]
    change _ =ᵈ (match nonzeroPair (forgetNonzero (swap q)) with
      | none => pure (none, none)
      | some q => (fun a : Announcements G count × Option (Masks F hidden count) =>
        (some a.1, a.2)) <$> candidateSim s x c (basePoints base q))
    rw [nonzeroPair_forget]
    change _ =ᵈ (fun a : Announcements G count × Option (Masks F hidden count) =>
      (some a.1, a.2)) <$> candidateSim s x c (basePoints base (swap q))
    have hp : basePoints base (swap q) = points q := canonical.apply_symm_apply _
    rw [hp]
    have law := (onRandomizers_eq_sim s w x c h cyclic q).map
      (fun a => (some a.1, a.2))
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at law
    simpa only [bind_map_left, rawRespond, pure_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      record] using law

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Exact two-holder equality, including prehash zeros and posthash aborts,
for a fixed public statement and issuer exponent. -/
theorem rawAttemptAt_eq (s : Statement F G G₂ hidden count) (wl wr : Witness F G hidden count)
    (x c : F) (hl : Related s x wl) (hr : Related s x wr)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val)) :
    rawAttemptAt s wl c =ᵈ rawAttemptAt s wr c := by
  let eL := pointsEquiv s wl x hl cyclic
  let eR := pointsEquiv s wr x hr cyclic
  let equiv := eL.trans eR.symm
  let tail (w : Witness F G hidden count) (r : F × F) := rawCommitAt s w r >>= fun a =>
    rawRespond s w a.2 c >>= fun z => pure (a.1, z)
  have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective (permuteRaw equiv).bijective).bind_left (tail wr)
  rw [bind_map_left] at he
  unfold rawAttemptAt rawCommit
  simp only [bind_assoc]
  refine (EvalDistEq.rfl.bind fun r => ?_).trans he
  change tail wl r =ᵈ tail wr (permuteRaw equiv r)
  cases ht : nonzeroPair r with
  | none => simp [tail, rawCommitAt, rawRespond, permuteRaw, ht]
  | some q =>
    change tail wl r =ᵈ tail wr (((nonzeroPair r).map (forgetNonzero ∘ equiv)).getD r)
    rw [ht, Option.map_some, Option.getD_some]
    change tail wl r =ᵈ tail wr (forgetNonzero (equiv q))
    unfold tail rawCommitAt
    rw [ht, nonzeroPair_forget]
    simp only [bind_map_left, rawRespond, pure_bind]
    let tag := fun a : Announcements G count × Option (Masks F hidden count) => (some a.1, a.2)
    have heL := (onRandomizers_eq_sim s wl x c hl cyclic q).map tag
    have heR := (onRandomizers_eq_sim s wr x c hr cyclic (equiv q)).map tag
    have hpt : eR (equiv q) = eL q := eR.apply_symm_apply _
    change _ =ᵈ tag <$> candidateSim s x c (eL q) at heL
    change _ =ᵈ tag <$> candidateSim s x c (eR (equiv q)) at heR
    rw [hpt] at heR
    have he' := heL.trans heR.symm
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at he'
    exact he'

variable {Address : Type} [DecidableEq Address]

/-- Output of one BBS core proof run, including the cache and every
entered attempt. -/
structure FSOutput (F G Address : Type) (hidden count : Nat) where
  accepted : Option (Announcements G count × F × Masks F hidden count)
  entered : List (Address × F)
  cache : Socket.Cache Address F

private def ask (encode : Announcements G count → Address)
    (cache : Socket.Cache Address F) (a : Option (Announcements G count)) : ProbComp (F × Socket.Cache Address F) :=
  match a with
  | none => pure (0, cache)
  | some a => (Socket.roStep (encode a)).run cache

private noncomputable def rawAttempt (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) (cache : Socket.Cache Address F) :
    ProbComp (Option (Announcements G count) × (F × Socket.Cache Address F) × Option (Masks F hidden count)) := do
  let (a, state) ← rawCommit s w
  let (c, nextCache) ← ask encode cache a
  let z ← rawRespond s w state c
  pure (a, (c, nextCache), z)

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem rawAttempt_eq (s : Statement F G G₂ hidden count) (wl wr : Witness F G hidden count)
    (x : F) (hl : Related s x wl) (hr : Related s x wr)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val))
    (encode : Announcements G count → Address) (cache : Socket.Cache Address F) :
    rawAttempt s wl encode cache =ᵈ rawAttempt s wr encode cache :=
  Socket.fixChal _ _ _ _ (ask encode cache) (rawAttemptAt_eq s wl wr x · hl hr cyclic)

/-- The exact capped uniform-scalar BBS holder. A prehash abort consumes
one attempt without an oracle call. A posthash abort preserves the entered
lookup and resumes from that cache. -/
noncomputable def prove (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) : Nat → Socket.Cache Address F → ProbComp (FSOutput F G Address hidden count)
  | 0, cache => pure ⟨none, [], cache⟩
  | n + 1, cache => do
    let (a, (c, nextCache), z) ← rawAttempt s w encode cache
    let entered := (a.map fun m => (encode m, c)).toList
    match a, z with
    | some a, some z => pure ⟨some (a, c, z), entered, nextCache⟩
    | _, _ =>
      let out ← prove s w encode n nextCache
      pure { out with entered := entered ++ out.entered }

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Complete two-holder BBS privacy at the uniform-scalar boundary. This
includes the four-attempt holder with exact prehash and posthash retries,
all entered addresses, the returned proof and the final oracle cache. -/
theorem prove_eq (s : Statement F G G₂ hidden count) (wl wr : Witness F G hidden count)
    (x : F) (hl : Related s x wl) (hr : Related s x wr)
    (cyclic : ∀ y : Nonzero G, Function.Bijective (fun r : F => r • y.val))
    (encode : Announcements G count → Address) (tries : Nat) (cache : Socket.Cache Address F) :
    prove s wl encode tries cache =ᵈ prove s wr encode tries cache := by
  induction tries generalizing cache with
  | zero => exact EvalDistEq.rfl
  | succ n ih =>
    unfold prove
    refine (rawAttempt_eq s wl wr x hl hr cyclic encode cache).bind ?_
    rintro ⟨_ | a, ⟨c, nextCache⟩, _ | z⟩
    all_goals first
      | exact EvalDistEq.rfl
      | exact (ih nextCache).bind fun _ => EvalDistEq.rfl

/-- Field scalars scheduled for one core attempt, including masks that may
be unused after a prehash failure. -/
abbrev AttemptTape (F : Type) (hidden count : Nat) := (F × F) × Masks F hidden count

private noncomputable def attemptFromTape (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) (cache : Socket.Cache Address F)
    (tape : AttemptTape F hidden count) :
    ProbComp (Option (Announcements G count) × (F × Socket.Cache Address F) × Option (Masks F hidden count)) := do
  let (a, state) := match nonzeroPair tape.1 with
    | none => (none, none)
    | some q => (some (first s w q tape.2), some (q, tape.2))
  let (c, nextCache) ← ask encode cache a
  let z ← rawRespond s w state c
  pure (a, (c, nextCache), z)

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem rawAttempt_eq_sampled (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) (cache : Socket.Cache Address F) :
    rawAttempt s w encode cache =ᵈ (($ᵗ AttemptTape F hidden count) >>= attemptFromTape s w encode cache) := by
  unfold rawAttempt
  have he := (rawCommit_eager_eq s w).bind_left fun a => do
    let (c, nextCache) ← ask encode cache a.1
    let z ← rawRespond s w a.2 c
    pure (a.1, (c, nextCache), z)
  simp only [bind_assoc, bind_map_left] at he
  refine he.trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind (F × F) (Masks F hidden count)]
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl

/-- Use a predetermined tape with one record per possible BBS attempt. -/
noncomputable def proveFromTape (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) : List (AttemptTape F hidden count) →
      Socket.Cache Address F → ProbComp (FSOutput F G Address hidden count)
  | [], cache => pure ⟨none, [], cache⟩
  | tape :: rest, cache => do
    let (a, (c, nextCache), z) ← attemptFromTape s w encode cache tape
    let entered := (a.map fun m => (encode m, c)).toList
    match a, z with
    | some a, some z => pure ⟨some (a, c, z), entered, nextCache⟩
    | _, _ =>
      let out ← proveFromTape s w encode rest nextCache
      pure { out with entered := entered ++ out.entered }

omit [AddCommGroup G₂] [Module F G₂] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Sampling all independent attempt tapes eagerly preserves the entire
holder law, including early exits, no-query aborts and the final cache. -/
theorem proveFromTape_uniform (s : Statement F G G₂ hidden count) (w : Witness F G hidden count)
    (encode : Announcements G count → Address) (n : Nat) (cache : Socket.Cache Address F) :
    ((OracleComp.replicate n ($ᵗ AttemptTape F hidden count)) >>= fun tape => proveFromTape s w encode tape cache) =ᵈ
      prove s w encode n cache := by
  induction n generalizing cache with
  | zero => simp [OracleComp.replicate_zero, proveFromTape, prove]
  | succ n ih =>
    rw [OracleComp.replicate_succ_bind, prove]
    let finish (a : Option (Announcements G count) × (F × Socket.Cache Address F) × Option (Masks F hidden count)) :
        ProbComp (FSOutput F G Address hidden count) := do
      let (a, (c, nextCache), z) := a
      let entered := (a.map fun m => (encode m, c)).toList
      match a, z with
      | some a, some z => pure ⟨some (a, c, z), entered, nextCache⟩
      | _, _ =>
        let out ← prove s w encode n nextCache
        pure { out with entered := entered ++ out.entered }
    have he := (rawAttempt_eq_sampled s w encode cache).symm.bind_left finish
    simp only [bind_assoc] at he
    refine EvalDistEq.trans ?_ he
    simp only [bind_assoc]
    refine EvalDistEq.bind_right ($ᵗ AttemptTape F hidden count : ProbComp _) fun tape => ?_
    simp only [pure_bind, proveFromTape]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.rfl.bind fun z => ?_
    let advance (nextCache : Socket.Cache Address F) (entered : List (Address × F)) :
        (OracleComp.replicate n ($ᵗ AttemptTape F hidden count) >>= fun rest =>
          proveFromTape s w encode rest nextCache >>= fun out => pure { out with entered := entered ++ out.entered }) =ᵈ
        (prove s w encode n nextCache >>= fun out => pure { out with entered := entered ++ out.entered }) := by
      have he := (ih nextCache).bind_left (fun out => (pure { out with entered := entered ++ out.entered } :
        ProbComp (FSOutput F G Address hidden count)))
      simpa only [bind_assoc] using he
    unfold finish
    rcases z with ⟨_ | a, ⟨c, nextCache⟩, _ | responses⟩
    · exact advance nextCache []
    · exact advance nextCache []
    · exact advance nextCache [(encode a, c)]
    · exact OracleComp.EvalDistEq.bind_const _ _

end Draw

end DeviceBinding.BbsVectorPrivacy
