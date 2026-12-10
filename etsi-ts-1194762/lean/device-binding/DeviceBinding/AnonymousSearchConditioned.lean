-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchBounds
import DeviceBinding.AnonymousSearchSigning
import DeviceBinding.ShakeForkSettledTape

/-! Resolve all private effects of one indexed wallet while retaining the
canonical SHAKE coordinate as an oracle program. The same supported eager
family is represented at every SHAKE table by the same bounded program. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork Signing.ReplayAuxiliary
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {honest : Nat} {A : Type}

abbrev IndexedLog (h : Nat) := Signing.PassLog P256Scalar (SignRequest h)
abbrev Cells (h : Nat) := Nat × SignRequest h → Response

def asksShake : (WalletClient honest).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance (t : (WalletClient honest).Domain) : Decidable (asksShake t) := by
  rcases t with p | (x | k) <;> simp only [asksShake] <;> infer_instance

private def routed (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) :
    QueryImpl (WalletClient honest) (StateT (IndexedLog honest × TapeState) (OracleComp DigestShake))
  | .inl (.inl n) => fun (log,tape) =>
    let z := deterministicTape n tape
    pure (z.1,log,z.2)
  | .inl (.inr req) => fun (log,tape) =>
    let r := cells (log.1,req)
    pure (r,Signing.advanceLog log req r,tape)
  | .inr (.inl (.inl k)) => pure (sha k)
  | .inr (.inl (.inr (dst,msg))) => pure (bbsScalarView (toFieldWord (fixedExpand sha msg dst)))
  | .inr (.inr k) => match ShakeProjection.readAddress k with
    | none => pure (outside k)
    | some d => StateT.lift (DigestShake.query d : OracleComp DigestShake _)

private def addr : QueryImpl (IndexedPhysical honest)
    (StateT (IndexedLog honest) (OracleComp (IndexedReplies honest)))
  | .inl n => StateT.lift ((IndexedReplies honest).query (.inl n))
  | .inr req => fun log => (fun r => (r,Signing.advanceLog log req r)) <$>
      ((IndexedReplies honest).query (.inr (log.1,req)) : OracleComp (IndexedReplies honest) _)

private def evalCoins (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (log : IndexedLog honest) (c : DigestWords) :=
  simulateQ (Signing.Table.fixed cells)
    ((simulateQ addr (simulateQ (resolve (answersAt sha (joinedShake outside c))) P)).run log)

private theorem interpreted (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (log : IndexedLog honest) (tape : TapeState) (c : DigestWords) :
    runAt ((simulateQ (routed cells sha outside) P).run (log,tape)) c =
      (fun z : (A × IndexedLog honest) × TapeState => (z.1.1,z.1.2,z.2))
        ((simulateQ (r := StateM TapeState) deterministicTape (evalCoins cells sha outside P log c)).run tape) := by
  induction P using OracleComp.inductionOn generalizing log tape with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [evalCoins, runAt, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rcases t with (n | req) | ((k | ⟨dst,msg⟩) | k)
    · have small := ih (deterministicTape n tape).1 log (deterministicTape n tape).2
      simp only [routed, resolve, addr, Signing.Table.fixed, StateT.run_lift, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, simulateQ_pure, bind_assoc, pure_bind, StateT.run_pure] at *
      convert small using 1 <;> rfl
    · have small := ih (cells (log.1,req)) (Signing.advanceLog log req (cells (log.1,req))) tape
      simp only [routed, resolve, addr, Signing.Table.fixed, simulateQ_spec_query,
        StateT.run, simulateQ_pure, simulateQ_map, map_pure, pure_bind] at *
      convert small using 1
      rfl
    · simpa [routed, resolve, answersAt] using ih (sha k) log tape
    · simpa [routed, resolve, answersAt] using ih (bbsScalarView (toFieldWord (fixedExpand sha msg dst))) log tape
    · cases h : ShakeProjection.readAddress k with
      | none => simpa [routed, resolve, answersAt, h, joinedShake] using ih (outside k) log tape
      | some d =>
        simpa [routed, resolve, answersAt, h, joinedShake, StateT.run_lift, simulateQ_spec_query]
          using ih (c d) log tape

private theorem routed_budget (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (log : IndexedLog honest) (tape : TapeState) (q : Nat) (budget : IsQueryBoundP P asksShake q) :
    IsQueryBoundP ((simulateQ (routed cells sha outside) P).run (log,tape)) (fun _ => True) q := by
  rw [isQueryBoundP_iff_isChargeBound] at budget ⊢
  apply budget.run_liftM
  intro t start
  rcases t with (n | req) | ((k | ⟨dst,msg⟩) | k)
  · exact PFunctor.FreeM.isChargeBound_pure _
  · exact PFunctor.FreeM.isChargeBound_pure _
  · exact PFunctor.FreeM.isChargeBound_pure _
  · exact PFunctor.FreeM.isChargeBound_pure _
  · cases h : ShakeProjection.readAddress k with
    | none =>
      simp only [routed, h, StateT.run_pure]
      exact PFunctor.FreeM.isChargeBound_pure _
    | some d =>
      simp only [routed, h, StateT.run_lift]
      apply PFunctor.FreeM.IsChargeBound.bind (B₂ := 0)
      · rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
        decide
      · intro w
        exact PFunctor.FreeM.isChargeBound_pure _

/-- Every jointly supported, post-signing-table response family from the actual
indexed wallet has a single deterministic digest-oracle realization with the
original SHAKE query budget, including its logical signing log. -/
theorem supported_program (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (F : DigestWords → A × Signing.Log P256Scalar (SignRequest honest)) (q : Nat)
    (budget : IsQueryBoundP P asksShake q)
    (supported : F ∈ support (fixedTape.eagerTable (fun c =>
      simulateQ (Signing.Table.fixed cells) (openPass (answersAt sha (joinedShake outside c)) P)))) :
    ∃ R : OracleComp DigestShake (A × Signing.Log P256Scalar (SignRequest honest)),
      IsQueryBoundP R (fun _ => True) q ∧ ∀ c, runAt R c = F c := by
  obtain ⟨tape, law⟩ := eagerTable_fixedEnvironment _ F supported
  let st : TapeState := (tape, fixedTape.begin)
  let R := (fun z : A × IndexedLog honest × TapeState => (z.1,z.2.1.2)) <$>
    (simulateQ (routed cells sha outside) P).run ((0,[]),st)
  refine ⟨R,(isQueryBoundP_map_iff ..).mpr (routed_budget cells sha outside P (0,[]) st q budget),?_⟩
  intro c
  have observed := law c
  change ((simulateQ (r := StateM TapeState) deterministicTape
    (simulateQ (Signing.Table.fixed cells) ((fun z : A × IndexedLog honest => (z.1,z.2.2)) <$>
      (simulateQ addr (simulateQ (resolve (answersAt sha (joinedShake outside c))) P)).run (0,[])))).run st).1 = F c at observed
  simp only [simulateQ_map, StateT.run_map] at observed
  have eq := interpreted cells sha outside P (0,[]) st c
  change runAt R c = F c
  simp only [R, runAt, simulateQ_map]
  exact (congrArg (fun z : A × IndexedLog honest × TapeState => (z.1,z.2.1.2)) eq).trans observed

open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials

noncomputable def drawWords : ProbComp DigestWords :=
  @uniformSample DigestWords (@instSampleableTypePiFintype BindingDigest inferInstance Prefix128 inferInstance)

/-- Explicit trial search in a fixed response family. Each evaluation for a
candidate changes one free word and skips all cells previously queried during
registration and issuance. The returned original includes its logical signing log. -/
noncomputable def familySearch {Z : Type} (F : DigestWords → Z) (prior : BindingDigest → Option Prefix128)
    (accepted : Z → Bool) (root : Z → BindingDigest) (T : Nat) : ProbComp (Z × Option Prefix128) := do
  let c ← drawWords
  let family := fun w : DigestWords => F (fun k => (prior k).getD (w k))
  let good := fun z => accepted z && (prior (root z)).isNone
  (fun xs => (family c, firstPassing (partnerTest family good root (fun _ w => w) c) xs)) <$>
    ($ᵗ (Fin T → Prefix128) : ProbComp _)

theorem supported_search_miss (cells : Cells honest) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (F : DigestWords → A × Signing.Log P256Scalar (SignRequest honest)) (q h T : Nat)
    (budget : IsQueryBoundP P asksShake q)
    (supported : F ∈ support (fixedTape.eagerTable (fun c =>
      simulateQ (Signing.Table.fixed cells) (openPass (answersAt sha (joinedShake outside c)) P))))
    (prior : BindingDigest → Option Prefix128) (accepted : A × Signing.Log P256Scalar (SignRequest honest) → Bool)
    (root : A × Signing.Log P256Scalar (SignRequest honest) → BindingDigest) :
    Pr{let z ← familySearch F prior accepted root T}[
      (accepted z.1 && (prior (root z.1)).isNone) = true ∧ z.2 = none] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  obtain ⟨R, spent, out⟩ := supported_program cells sha outside P F q budget supported
  let actual := fun c : DigestWords => F (fun k => (prior k).getD (c k))
  have eq : runAt (withPrefix prior R) = actual := by
    funext c
    rw [withPrefix_run, out]
  have bound := shake_miss prior R accepted root q h T spent
  dsimp only at bound
  unfold familySearch
  unfold attempt at bound
  rw [eq] at bound
  have events : (do
      let c ← drawWords
      (fun xs => (actual c, firstPassing (partnerTest actual (fun z => accepted z && (prior (root z)).isNone)
        root (fun _ w => w) c) xs)) <$> ($ᵗ (Fin T → Prefix128) : ProbComp _)) =
      (fun z : DigestWords × Option Prefix128 => (actual z.1,z.2)) <$> (do
        let c ← drawWords
        (fun xs => (c, firstPassing (partnerTest actual (fun z => accepted z && (prior (root z)).isNone)
          root (fun _ w => w) c) xs)) <$> ($ᵗ (Fin T → Prefix128) : ProbComp _)) := by
    simp only [map_bind, Functor.map_map]
  rw [events, prEvent_map]
  exact bound

end DeviceBinding.AnonymousEnrollment.Search
