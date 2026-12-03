-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.ProjectedCoreSign

/-! # Public signing hash and the guarded BBS-to-AGM signer reduction -/
namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

variable {F G Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]

/-- The signer can be exchanged independently of the ideal public hash only
in this split-table experiment. -/
noncomputable def splitWithSigning
    (signer : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp)) :
    QueryImpl (SignHashSpec F G) (StateT (ScalarTable F × ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => fun st => do
      let (e, pub) ← (readScalar a).run st.1
      pure (e, pub, st.2)
  | .inr (.inr m) => fun st => do
      let (sig, sk) ← (signer m).run st.2
      pure (sig, st.1, sk)

omit [Field F] [AddCommGroup G] [Module F G] in
private theorem forwarding_splitWith
    (signer : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp)) :
    QueryImpl.nest forwardHashClient (signingWithCoins signer) = splitWithSigning signer := by
  funext t
  apply StateT.ext
  rintro ⟨pub, secret⟩
  rw [nest_run]
  rcases t with n | (a | m)
  · simp [forwardHashClient, signingWithCoins, splitWithSigning, StateT.run_lift, liftM, QueryImpl.ofLift_apply]
  · change _ <$> (simulateQ (signingWithCoins signer)
      (liftM ((readScalar a).run pub) : OracleComp (SignPort F G) _)).run secret = _
    rw [simulateQ_add_lift_run]
    simp [splitWithSigning, StateT.run]
  · change _ <$> (simulateQ (signingWithCoins signer)
      (do let sig ← (liftM ((SignPort F G).query (.inr m)) : OracleComp (SignPort F G) _)
          pure (sig, pub))).run secret = _
    simp [splitWithSigning, signingWithCoins, StateT.run]
    change _ <$> (((fun a => (a, pub)) <$> signer m).run secret) = _
    rw [StateT.run_map, Functor.map_map]
    rfl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- Resolve all public lookups using independent coins and keep the original
private signer external. This identity also holds for a signing oracle that
refuses zero scalars and remembers them. -/
theorem forwardHashClient_run_signer
    (signer : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp))
    (p : OracleComp (SignHashSpec F G) Out) (pub secret : ScalarTable F) :
    (simulateQ (signingWithCoins signer) ((simulateQ forwardHashClient p).run pub)).run secret =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (splitWithSigning signer) p).run (pub, secret) := by
  rw [simulateQ_nest', forwarding_splitWith]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
private theorem liftCoins_zero {α : Type} (pc : ProbComp α) :
    IsQueryBoundP (liftM pc : OracleComp (SignPort F G) α) (fun q => q.isRight = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q next ih =>
    change IsQueryBoundP ((liftM ((SignPort F G).query (.inl q)) : OracleComp (SignPort F G) _) >>= fun a => liftM (next a)) _ _
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun a => ih a⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- Public signing-hash lookups do not consume signing requests. -/
theorem forwardHashClient_signingBudget (p : OracleComp (SignHashSpec F G) Out) (pub : ScalarTable F) (qs : Nat)
    (budget : IsQueryBoundP p (fun q => q matches .inr (.inr _)) qs) :
    IsQueryBoundP ((simulateQ forwardHashClient p).run pub) (fun q => q.isRight = true) qs := by
  refine budget.simulateQ_run_StateT_of_step (fun q st => ?_) pub
  rcases q with n | (a | m)
  · rw [show (forwardHashClient (F := F) (G := G) (.inl n)).run st =
        (liftM ((SignPort F G).query (.inl n)) >>= fun a => pure (a, st)) from rfl]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp)) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact liftCoins_zero ((readScalar a).run st)
  · rw [show (forwardHashClient (F := F) (G := G) (.inr (.inr m))).run st =
        (liftM ((SignPort F G).query (.inr m)) >>= fun a => pure (a, st)) from rfl]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- On the independent public table, refusing zero scalars costs at most
`qs / |F|`. This accounts for clients interleaving public queries, repeated
signatures, and private randomness. -/
theorem splitZeroRefusal_loss [Fintype F] (ip : IssuerParams F) (gv : Nat → G) (x : F)
    (p : OracleComp (SignHashSpec F G) Out) (qs : Nat)
    (budget : IsQueryBoundP p (fun q => q matches .inr (.inr _)) qs) (win : Out → Prop) :
    Pr{let z ← (simulateQ (splitWithSigning (refuseZeroSigner ip gv x)) p).run (fun _ => none, fun _ => none)}[win z.1] ≤
      Pr{let z ← (simulateQ (splitWithSigning (signImpl ip gv x)) p).run (fun _ => none, fun _ => none)}[win z.1] +
      (qs : ℝ≥0∞) / Fintype.card F := by
  have hz := cachedRefusal_loss ip gv x ((simulateQ forwardHashClient p).run (fun _ => none)) qs
    (forwardHashClient_signingBudget p (fun _ => none) qs budget) (fun z => win z.1)
  rw [forwardHashClient_run_signer, forwardHashClient_run_signer] at hz
  simpa only [prEvent_norm] using hz

/-- The independent public and private signing handlers treat denied lengths,
identity public keys and identity numerators as a deterministic refusal.
The filter is applied only after the private cache projection. -/
def staticSignFilter (allow : List F → Bool) : QueryImpl (SignHashSpec F G) (OracleComp (SignHashSpec F G))
  | .inl n => (SignHashSpec F G).query (.inl n)
  | .inr (.inl a) => (SignHashSpec F G).query (.inr (.inl a))
  | .inr (.inr m) => if allow m then (SignHashSpec F G).query (.inr (.inr m)) else pure none

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
theorem staticSignFilter_budget (allow : List F → Bool) (p : OracleComp (SignHashSpec F G) Out) (qs : Nat)
    (budget : IsQueryBoundP p (fun q => q matches .inr (.inr _)) qs) :
    IsQueryBoundP (simulateQ (staticSignFilter allow) p) (fun q => q matches .inr (.inr _)) qs := by
  refine IsQueryBoundP.simulateQ_of_step budget (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | (a | m) <;> try contradiction
    cases h : allow m
    · simp [staticSignFilter, h]
    · simp only [staticSignFilter, h, ite_true]
      exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rcases t with n | (a | m)
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    · exact (ht rfl).elim

variable [DecidableEq G]

private theorem earlyStatic_step (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat)
    (t : (SignHashSpec F G).Domain) :
    simulateQ (splitWithSigning (refuseZeroSigner ip gv x)) (staticSignFilter (signEligible ip gv x L) t) =
      earlyCheckedSplit ip gv x L t := by
  rcases t with n | (a | m)
  · simp [staticSignFilter, splitWithSigning, earlyCheckedSplit]
  · simp [staticSignFilter, splitWithSigning, earlyCheckedSplit]
  · cases h : signEligible ip gv x L m
    · apply StateT.ext
      intro st
      simp [staticSignFilter, earlyCheckedSplit, earlyCheckedSigner, h, StateT.run]
      rfl
    · simp [staticSignFilter, splitWithSigning, earlyCheckedSplit, earlyCheckedSigner, h]

theorem earlyStatic_run (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat) (p : OracleComp (SignHashSpec F G) Out) :
    simulateQ (earlyCheckedSplit ip gv x L) p =
      simulateQ (splitWithSigning (refuseZeroSigner ip gv x))
        (simulateQ (staticSignFilter (signEligible ip gv x L)) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, earlyStatic_step]
    rw [bind_congr ih]

section PublicGuard

variable {G2 : Type} [AddCommGroup G2] [Module F G2] [DecidableEq G2]

/-- The eligibility filter uses only the public key and public generators. -/
def publicSignEligible (ip : IssuerParams F) (gv : Nat → G) (L : Nat) (W : G2) (m : List F) : Bool :=
  decide (W ≠ 0 ∧ m.length = L ∧ issuerB ip gv m ≠ 0)

omit [SampleableType F] in
theorem publicSignEligible_eq (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat)
    (base : G2) (hb : base ≠ 0) :
    publicSignEligible ip gv L (x • base) = signEligible ip gv x L := by
  funext m
  simp [publicSignEligible, signEligible, smul_eq_zero, hb]

/-- Compose the actual public signing-hash key-recovery hop, late CoreSign
refusals and the adaptive zero-scalar loss. The surviving signing oracle is
the standard AGM one and only the independent public table is simulated. -/
theorem coreSignTypedTrial_ordinary [Fintype F] (ip : IssuerParams F) (L n0 nh : Nat) (g : G) (base : G2)
    (hb : base ≠ 0) (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out)
    (qs : Nat) (budget : ∀ g points W, IsQueryBoundP (client g points W) (fun q => q matches .inr (.inr _)) qs)
    (win : Out → Prop) :
    let guarded := fun g (points : Fin (n0 + nh) → G) W =>
      simulateQ (staticSignFilter (publicSignEligible ip (genVal g fun i : Fin n0 => points (Fin.castAdd nh i)) L W))
        (client g points W)
    let checked := fun g points W => simulateQ (checkedSignInterface L W) (client g points W)
    Pr{let o ← coreSignTypedTrial ip L n0 nh g base client}[win o] ≤
      Pr{let o ← publicHashSigningTrial ip false n0 nh g base guarded}[win o] +
      Pr{let b ← keyRecExperiment ip n0 nh g base (signingHashKeyRecovery base checked)}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F := by
  intro guarded checked
  have hop := coreSignTypedTrial_early ip L n0 nh g base hb client win
  refine hop.trans ?_
  rw [add_right_comm]
  apply add_le_add _ le_rfl
  simp only [publicHashSigningTrial, guarded, Bool.false_eq_true, ite_false, StateT.run'_eq, prEvent_norm]
  apply Agm.prEvent_bind_le_add_const
  intro y
  apply Agm.prEvent_bind_le_add_const
  intro x
  let points := fun i : Fin (n0 + nh) => y i • g
  let gv := genVal g fun i : Fin n0 => points (Fin.castAdd nh i)
  let filtered := simulateQ (staticSignFilter (signEligible ip gv x L)) (client g points (x • base))
  have he := splitZeroRefusal_loss ip gv x filtered qs
    (staticSignFilter_budget _ _ _ (budget g points (x • base))) win
  rw [← earlyStatic_run] at he
  have hs : splitWithSigning (signImpl ip gv x) = splitSignHash ip gv x := rfl
  simpa only [prEvent_norm, filtered, ← publicSignEligible_eq ip gv x L base hb, hs, points, gv] using he

end PublicGuard

end Agm.Bbs
