-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSigningHistory
import DeviceBinding.ShakeForkOriginalLaw

/-! # Addressed signing in an anonymous wallet replay

The private signing handle enters the memo address along with the ordinal
and exact message. It routes the call and is never hashed into the device
message. Public hash requests pass through the adapter.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay
open Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat}

abbrev SignRequest (honest : Nat) := Fin honest × ByteArray
abbrev IndexedReplies (honest : Nat) := Signing.Table.ReplySpec P256Scalar (SignRequest honest)
abbrev IndexedMemo (honest : Nat) := Signing.SigningTapeMemo P256Scalar (SignRequest honest)

private def addressRequest : QueryImpl (Signing.SigningSpec P256Scalar (SignRequest honest))
    (StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (IndexedReplies honest)))
  | .inl n => StateT.lift ((IndexedReplies honest).query (.inl n))
  | .inr req => fun log => (fun reply => (reply, Signing.advanceLog log req reply)) <$>
      ((IndexedReplies honest).query (.inr (log.1, req)) : OracleComp (IndexedReplies honest) _)

/-- Every pass restarts the ordinal and the logical log. The caller threads
the returned memo through the forks. Only cache misses forward a physical
signing call. The immutable original physical log is retained separately. -/
def indexedTapePass {A : Type} (P : OracleComp (WalletClient honest) A) (memo : IndexedMemo honest) :
    OracleComp (WalletClient honest) ((A × Signing.Log P256Scalar (SignRequest honest)) × IndexedMemo honest) :=
  forwardTapePass
    ((fun (z : A × Signing.PassLog P256Scalar (SignRequest honest)) => (z.1,z.2.2)) <$>
      (simulateQ (relay addressRequest) P).run (0, [])) memo

private theorem addressRequest_budget (t : (Signing.SigningSpec P256Scalar (SignRequest honest)).Domain)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    IsQueryBoundP ((addressRequest t).run st) (fun u => u.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  cases t with
  | inl n =>
    change IsQueryBoundP ((StateT.lift ((IndexedReplies honest).query (.inl n)) :
      StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (IndexedReplies honest)) _).run st) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun a _ => isQueryBoundP_pure _ _ _)
  | inr req =>
    change IsQueryBoundP (_ <$> ((IndexedReplies honest).query (.inr (st.1, req)) :
      OracleComp (IndexedReplies honest) _)) _ 1
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

/-- The bound counts physical signing requests over all keys, including
calls returning refusal, for any starting memo. -/
theorem indexedTapePass_signBudget {A : Type} (P : OracleComp (WalletClient honest) A)
    (memo : IndexedMemo honest) (s : Nat)
    (bound : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) s) :
    IsQueryBoundP (indexedTapePass P memo) (fun t => baseCost Sum.isRight t = true) s := by
  apply forwardTapePass_baseBudget
  rw [isQueryBoundP_map_iff]
  exact relay_baseBudget _ Sum.isRight Sum.isRight addressRequest_budget _ _ s bound

private def indexedSign (req : SignRequest honest) : OracleComp (WalletClient honest)
    (Option (Signing.Signature P256Scalar)) :=
  (WalletClient honest).query (.inl (.inr req))

/-- Direct pass logging leaves all oracle calls open, including signing
requests on messages already submitted earlier in the pass. -/
private def indexedLogPass : QueryImpl (WalletClient honest) (StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (WalletClient honest)))
  | .inl (.inr msg) => fun st => (fun sig => (sig, Signing.advanceLog st msg sig)) <$> indexedSign msg
  | t => StateT.lift ((WalletClient honest).query t)

private theorem indexedForwardOriginal {A : Type} (P : OracleComp (WalletClient honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) (cache : Signing.SigningCache P256Scalar (SignRequest honest))
    (fresh : Signing.EmptyAfter cache st.1) :
    (simulateQ (relay Signing.Table.forward) ((simulateQ (relay addressRequest) P).run st)).run' cache =
      (simulateQ indexedLogPass P).run st := by
  induction P using OracleComp.inductionOn generalizing st cache with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run'_bind']
    rcases t with (n | msg) | aux
    · have step : (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward)
          ((relay (Aux := ReplayAux) addressRequest (.inl (.inl n))).run st)).run cache =
          (fun v => ((v, st), cache)) <$> ((WalletClient honest).query (.inl (.inl n)) : OracleComp (WalletClient honest) _) := by
        change (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward) ((fun v => (v, st)) <$> (((IndexedReplies honest) + ReplayAux).query (.inl (.inl n)) :
          OracleComp ((IndexedReplies honest) + ReplayAux) _))).run cache = _
        rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
        rfl
      rw [step]
      change _ = (StateT.lift ((WalletClient honest).query (.inl (.inl n))) :
        StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (WalletClient honest)) _).run st >>= _
      rw [StateT.run_lift]
      simp only [bind_map_left, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v st cache fresh
    · have miss := fresh st.1 msg le_rfl
      have step : (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward)
          ((relay (Aux := ReplayAux) addressRequest (.inl (.inr msg))).run st)).run cache =
          (fun v => ((v, Signing.advanceLog st msg v), Function.update cache (st.1,msg) (some v))) <$> indexedSign msg := by
        change (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward) (embed (Aux := ReplayAux)
          ((fun v => (v, Signing.advanceLog st msg v)) <$> ((IndexedReplies honest).query (.inr (st.1,msg)) : OracleComp (IndexedReplies honest) _)))).run cache = _
        simp only [embed, simulateQ_map, simulateQ_spec_query, StateT.run_map]
        change _ <$> (embed (Aux := ReplayAux) ((Signing.Table.forward (.inr (st.1,msg))).run cache)) = _
        simp [Signing.Table.forward, StateT.run, miss, embed, indexedSign, Functor.map_map]
      rw [step]
      change _ = ((fun v => (v, Signing.advanceLog st msg v)) <$> indexedSign msg) >>= _
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      apply bind_congr
      intro v
      apply ih
      intro i m hi
      have ne : (i,m) ≠ (st.1,msg) := by
        intro same
        have eq := congrArg Prod.fst same
        change st.1 + 1 ≤ i at hi
        change i = st.1 at eq
        omega
      rw [Function.update_of_ne ne]
      exact fresh i m (Nat.le_trans (Nat.le_succ _) hi)
    · simp only [relay_aux, simulateQ_map, simulateQ_spec_query, StateT.run_map, indexedLogPass,
        StateT.run_lift, bind_map_left]
      exact bind_congr fun v => ih v st cache fresh

/-- The first memoized pass returns exactly the ordinary observed output
and signing log as an open oracle program. In particular this holds before
choosing the SHA-256 table or interpreting the physical signer. -/
private theorem indexedTapePass_original {A : Type} (P : OracleComp (WalletClient honest) A) :
    Prod.fst <$> indexedTapePass P (Rewinding.fixedTape.empty, fun _ => none) =
      (fun z => (z.1, z.2.2)) <$> (simulateQ indexedLogPass P).run (0, []) := by
  unfold indexedTapePass
  let body := (simulateQ (relay addressRequest) P).run (0, [])
  let tracked := (fun z : A × Signing.PassLog P256Scalar (SignRequest honest) => (z.1,z.2.2)) <$> body
  have tape := firstTapePass (Aux := ReplayAux) tracked (fun _ => none)
  have project := congrArg (fun prog => Prod.fst <$> prog) tape
  simp only [Functor.map_map] at project
  refine project.trans ?_
  have forward := indexedForwardOriginal P (0, []) (fun _ => none) (fun _ _ _ => rfl)
  rw [StateT.run'_eq] at forward
  have logged := congrArg (fun prog => (fun z : A × Signing.PassLog P256Scalar (SignRequest honest) => (z.1,z.2.2)) <$> prog) forward
  simpa only [tracked, body, simulateQ_map, StateT.run_map, Functor.map_map] using logged

private theorem indexedLogPass_output {A : Type} (P : OracleComp (WalletClient honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ indexedLogPass P).run' st = P := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    rcases t with (n | req) | aux
    · simp only [indexedLogPass, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v _
    · change ((fun v => (v, Signing.advanceLog st req v)) <$> indexedSign req) >>= _ = _
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      exact bind_congr fun v => ih v _
    · simp only [indexedLogPass, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v _

/-- Dropping the memo and the logical pass log gives back the original
wallet as an open oracle program. Consequently external signer histories,
earlier public reads and the returned presentation are preserved together. -/
theorem indexedTapePass_originalWallet {A : Type} (P : OracleComp (WalletClient honest) A) :
    (fun z => z.1.1) <$> indexedTapePass P (Rewinding.fixedTape.empty, fun _ => none) = P := by
  have observed := congrArg (fun prog => Prod.fst <$> prog) (indexedTapePass_original P)
  simp only [Functor.map_map] at observed
  refine observed.trans ?_
  exact indexedLogPass_output P (0, [])

/-- Replacing the first wallet call by the projected memoized pass
preserves the full frozen experiment, including the accepted verifier view,
successful issuances and each original physical signing history. -/
theorem runOriginal_indexedFirst {controlled L width limbs : Nat} {G1 Nonce State : Type}
    [AddCommGroup G1] [Module BLSScalar G1] [SampleableType Nonce]
    (I : Socket.Issuer BLSScalar G1 L) (schema : Schema L width limbs)
    (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
    (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) →
      OracleComp (IssueClient honest controlled L G1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) :
    runOriginal I schema profile read chooseControlled pre (fun st n =>
      (fun z => z.1.1) <$> indexedTapePass (wallet st n) (Rewinding.fixedTape.empty, fun _ => none)) =
      runOriginal I schema profile read chooseControlled pre wallet := by
  simp only [indexedTapePass_originalWallet]

end DeviceBinding.AnonymousEnrollment
