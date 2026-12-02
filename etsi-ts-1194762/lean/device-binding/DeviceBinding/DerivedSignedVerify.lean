-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedAuxExperiments
import DeviceBinding.SigningMixedLive

/-! # The original signing-aware verifier with separate ideal device oracles -/

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec ENNReal Socket Star

set_option exponentiation.threshold 1024

abbrev SignedAuxSpec (ScalarKey F Msg : Type) :=
  (ScalarKey →ₒ Nat) + (Msg →ₒ Option (Signing.Signature F))

abbrev SignedAuxState (ScalarKey F Msg : Type) :=
  Signing.PassLog F Msg × Cache ScalarKey FieldWord

def emptySignedAuxState {ScalarKey F Msg : Type} : SignedAuxState ScalarKey F Msg :=
  ((0, []), fun _ => none)

variable {ScalarKey H Root Index Word F Msg Out : Type}
variable [DecidableEq ScalarKey] [DecidableEq H] [DecidableEq Root] [DecidableEq Index]
variable [Fintype Index] [SampleableType Root] [SampleableType Word] [Inhabited Word]

/-- At each fixed addressed signing table, the scalar word cache is independent
of both device caches and the chronological signing log. -/
def fixedSignedAux (tab : Nat × Msg → Option (Signing.Signature F)) :
    QueryImpl (SignedAuxSpec ScalarKey F Msg) (StateT (SignedAuxState ScalarKey F Msg) ProbComp)
  | .inl key => fun st => (fun r => (bbsScalarView r.1, st.1, r.2)) <$> (Socket.roStep key).run st.2
  | .inr msg => fun st =>
      let v := tab (st.1.1, msg)
      pure (v, Signing.advanceLog st.1 msg v, st.2)

private abbrev SignedSource := Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)

private abbrev SignedState (ScalarKey H Root Index Word F Msg : Type) :=
  SignedAuxState ScalarKey F Msg × Cache H Root × Cache (Root × Index) Word

private def openSignedImpl :
    QueryImpl (SignedSource (ScalarKey := ScalarKey) (H := H) (Root := Root) (Index := Index)
      (Word := Word) (F := F) (Msg := Msg))
      (StateT (SignedState ScalarKey H Root Index Word F Msg) (OracleComp (Signing.Table.ReplySpec F Msg)))
  | .inl t => fun st => (fun r => (r.1, st.1, r.2)) <$>
      simulateQ Signing.coinsOpen ((Socket.twoImpl t).run st.2)
  | .inr (.inl key) => fun st => (fun r => (bbsScalarView r.1, (st.1.1, r.2), st.2)) <$>
      simulateQ Signing.coinsOpen ((Socket.roStep key).run st.1.2)
  | .inr (.inr msg) => fun st =>
      (fun v => (v, (Signing.advanceLog st.1.1 msg v, st.1.2), st.2)) <$>
        (Signing.Table.ReplySpec F Msg).query (.inr (st.1.1.1, msg))

omit [Fintype Index] [Inhabited Word] in
private theorem openSignedImpl_fixed
    (p : OracleComp (SignedSource (ScalarKey := ScalarKey) (H := H) (Root := Root)
      (Index := Index) (Word := Word) (F := F) (Msg := Msg)) Out)
    (tab : Nat × Msg → Option (Signing.Signature F)) (start : SignedState ScalarKey H Root Index Word F Msg) :
    simulateQ (Signing.Table.fixed tab) ((simulateQ openSignedImpl p).run start) =
      (simulateQ (separateDerived (fixedSignedAux tab)) p).run start := by
  induction p using OracleComp.inductionOn generalizing start with
  | pure _ => simp
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
      cases t with
      | inl t =>
          simp only [openSignedImpl, separateDerived, separateImpl, StateT.run, simulateQ_map,
            Signing.fixed_coins, bind_map_left]
          exact bind_congr fun z => ih z.1 (start.1, z.2)
      | inr t =>
          cases t with
          | inl key =>
              simp only [openSignedImpl, separateDerived, separateImpl, fixedSignedAux, StateT.run,
                simulateQ_map, Signing.fixed_coins, Functor.map_map, bind_map_left]
              exact bind_congr fun z => ih (bbsScalarView z.1) ((start.1.1, z.2), start.2)
          | inr msg =>
              simp only [openSignedImpl, separateDerived, separateImpl, fixedSignedAux, StateT.run,
                simulateQ_map, simulateQ_spec_query, Signing.Table.fixed, map_pure, pure_bind]
              exact ih _ _

section Scan

variable {n : Nat}

/-- Read the native scalar replies after the prover, in slot order. -/
def scalarSuffix (key : Fin n → Out → ScalarKey) (o : Out) :
    OracleComp (SignedAuxSpec ScalarKey F Msg) (Out × (Fin n → Nat)) :=
  (fun answers => (o, answers)) <$> seqFin (fun i =>
    (SignedAuxSpec ScalarKey F Msg).query (.inl (key i o)))

/-- The suffix consists only of scalar queries. The verifier's root read is
separate and uses the same device cache as the original prover. -/
def withScalarSuffix (key : Fin n → Out → ScalarKey)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out) :
    OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) (Out × (Fin n → Nat)) :=
  p >>= fun o => liftComp (scalarSuffix (F := F) (Msg := Msg) key o) (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg))

omit [DecidableEq ScalarKey] [DecidableEq H] [DecidableEq Root] [DecidableEq Index]
  [Fintype Index] [SampleableType Root] [SampleableType Word] [Inhabited Word] in
theorem withScalarSuffix_baseBudget (key : Fin n → Out → ScalarKey)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out)
    (count : ((Nat ⊕ H) ⊕ (Root × Index)) → Bool) (q : Nat)
    (hq : IsQueryBoundP p (fun t => baseCost count t = true) q) :
    IsQueryBoundP (withScalarSuffix key p) (fun t => baseCost count t = true) q := by
  unfold withScalarSuffix
  rw [← Nat.add_zero q]
  refine isQueryBoundP_bind hq (fun o _ => ?_)
  generalize he : scalarSuffix (F := F) (Msg := Msg) key o = prog
  clear he
  induction prog using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
      rw [liftComp_bind]
      change IsQueryBoundP
        (liftM ((Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)).query (.inr t)) >>= fun a =>
          liftComp (next a) (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg))) _ 0
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [baseCost]), fun a => ?_⟩
      exact ih a

abbrev RawSignedScore (ScalarKey Root Index Word F Msg Out : Type) (n : Nat) :=
  ((Out × (Fin n → Nat)) × SignedAuxState ScalarKey F Msg) × List (Root × (Index → Word)) → Bool

/-- Statefully run the original separate-oracle prover, scalar verifier scans,
and the device verifier's final root and raw derivation queries against one
live addressed signing port. -/
noncomputable def separateSignedVerify (scalarKey : Fin n → Out → ScalarKey) (rootKey : Out → H)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out)
    (score : RawSignedScore ScalarKey Root Index Word F Msg Out n) :
    OracleComp (Signing.Table.ReplySpec F Msg) Bool := do
  let z ← (simulateQ openSignedImpl (withScalarSuffix scalarKey p)).run
    (emptySignedAuxState, fun _ => none, fun _ => none)
  let r ← simulateQ Signing.coinsOpen
    ((simulateQ Socket.twoImpl (Socket.Derived.verBody (I := Index) (SubI := Word)
      (rootKey z.1.1))).run z.2.2)
  pure (score ((z.1, z.2.1), [r.1]))

/-- Fixing the signing addresses gives exactly the original scored experiment
of the stateful bridge, including the original successful signing log. -/
theorem separateSignedVerify_fixed (scalarKey : Fin n → Out → ScalarKey) (rootKey : Out → H)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out)
    (score : RawSignedScore ScalarKey Root Index Word F Msg Out n)
    (tab : Nat × Msg → Option (Signing.Signature F)) :
    simulateQ (Signing.Table.fixed tab) (separateSignedVerify scalarKey rootKey p score) =
      score <$> originalExperiment (fun z => [rootKey z.1.1]) (fixedSignedAux tab)
        (withScalarSuffix scalarKey p) emptySignedAuxState := by
  unfold separateSignedVerify originalExperiment
  simp only [simulateQ_bind, simulateQ_pure, openSignedImpl_fixed, Signing.fixed_coins, map_bind, map_pure,
    List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

end Scan
end DeviceBinding.DerivedAuxiliary
