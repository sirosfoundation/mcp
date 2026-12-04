-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SignedRawPublicExecution
import DeviceBinding.SharedShaAuthenticationBudget

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- A.6.1.2 for the BLS12-381 SHA-256 ciphersuite. The map uses the baseline
API identifier followed by the OCTETS-to-scalar suffix. -/
def disclosureOctetsTag : ByteArray :=
  "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_H2G_HM2S_S2S_MAP_MSG_TO_SCALAR_AS_HASH_".toUTF8

/-- The scalar assigned to one disclosed OCTETS word by the public SHA function. -/
def disclosureOctetsAt (table : ByteArray → BindingDigest) (word : ByteArray) : Nat :=
  bbsScalarView (toFieldWord (fixedExpand table word disclosureOctetsTag))

/-- Disclosed words and their answers stay in credential order and in the
disclosure order within each credential. -/
def disclosedScalarsAt (table : ByteArray → BindingDigest) (credentials : List (List ByteArray)) : List (List Nat) :=
  credentials.map (List.map (disclosureOctetsAt table))

def disclosureCount (credentials : List (List ByteArray)) : Nat := (credentials.map List.length).sum

def readDisclosureOctets (credentials : List (List ByteArray)) : OracleComp Client (List (List Nat)) :=
  credentials.mapM (List.mapM fun word => scalar (disclosureOctetsTag,word))

def readDisclosureOctetsRaw (credentials : List (List ByteArray)) : OracleComp Raw (List (List Nat)) :=
  credentials.mapM (List.mapM fun word => bbsScalarView <$> nativeExpand word disclosureOctetsTag)

/-- Attach the actual public map replies after the wallet's original output.
The parser for the ordered OCTETS words is supplied by the registered reader. -/
def decorateDisclosures {Out : Type} (plan : Out → List (List ByteArray)) (wallet : OracleComp Client Out) :
    OracleComp Client (Out × List (List Nat)) := do
  let out ← wallet
  let values ← readDisclosureOctets (plan out)
  pure (out,values)

private theorem scalar_sha_charge (key : InnerDigestNative.ScalarKey) :
    PFunctor.FreeM.IsChargeBound (scalar key) clientShaCharge 3 := by
  unfold scalar
  rw [OracleComp.liftM_def,PFunctor.FreeM.isChargeBound_liftObj_iff]
  exact le_rfl

private theorem readDisclosureRow_charge (row : List ByteArray) :
    PFunctor.FreeM.IsChargeBound (row.mapM fun word => scalar (disclosureOctetsTag,word))
      clientShaCharge (3*row.length) := by
  induction row with
  | nil => exact PFunctor.FreeM.isChargeBound_pure _
  | cons word words ih =>
    rw [List.mapM_cons,List.length_cons,show 3 * (words.length + 1) = 3 + (3*words.length+0) by omega]
    exact (scalar_sha_charge _).bind fun _ => ih.bind fun _ => PFunctor.FreeM.isChargeBound_pure _

theorem readDisclosureOctets_charge (credentials : List (List ByteArray)) :
    PFunctor.FreeM.IsChargeBound (readDisclosureOctets credentials) clientShaCharge (3*disclosureCount credentials) := by
  induction credentials with
  | nil => exact PFunctor.FreeM.isChargeBound_pure _
  | cons row rest ih =>
    have count : disclosureCount (row :: rest) = row.length + disclosureCount rest := rfl
    rw [readDisclosureOctets,List.mapM_cons,count,Nat.mul_add]
    exact (readDisclosureRow_charge row).bind fun _ =>
      ih.bind (B₂ := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _

theorem decorateDisclosures_sha {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (q entries : Nat)
    (budget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge q)
    (entryBound : ∀ o, disclosureCount (plan o) ≤ entries) :
    PFunctor.FreeM.IsChargeBound (decorateDisclosures plan wallet) clientShaCharge (q+3*entries) := by
  apply budget.bind
  intro out
  exact ((readDisclosureOctets_charge (plan out)).mono (Nat.mul_le_mul_left 3 (entryBound out))).bind
    (B₂ := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _

private theorem mapM_queryFree {A B : Type} (read : A → OracleComp Client B) (p : Client.Domain → Prop)
    [DecidablePred p] (free : ∀ a, IsQueryBoundP (read a) p 0) (xs : List A) :
    IsQueryBoundP (xs.mapM read) p 0 := by
  induction xs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact isQueryBoundP_bind (n := 0) (m := 0) (free a) fun _ _ =>
      isQueryBoundP_bind (n := 0) (m := 0) ih fun _ _ => isQueryBoundP_pure _ _ _

private theorem decorateDisclosures_bound {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (p : Client.Domain → Prop) [DecidablePred p] (q : Nat)
    (exempt : ∀ key : InnerDigestNative.ScalarKey, ¬p (.inr (.inl (.inr key))))
    (budget : IsQueryBoundP wallet p q) : IsQueryBoundP (decorateDisclosures plan wallet) p q := by
  have readFree (word : ByteArray) : IsQueryBoundP (scalar (disclosureOctetsTag,word)) p 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun h => False.elim (exempt _ h))
  exact isQueryBoundP_bind (n := q) (m := 0) budget fun out _ =>
    isQueryBoundP_bind (n := 0) (m := 0) (mapM_queryFree _ p (mapM_queryFree _ p readFree) (plan out))
      fun _ _ => isQueryBoundP_pure _ _ _

theorem decorateDisclosures_sign {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (s : Nat)
    (budget : IsQueryBoundP wallet (fun t => physicalSignCost t = true) s) :
    IsQueryBoundP (decorateDisclosures plan wallet) (fun t => physicalSignCost t = true) s :=
  decorateDisclosures_bound plan wallet _ s (fun _ => Bool.noConfusion) budget

theorem decorateDisclosures_shake {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (q : Nat) (budget : IsQueryBoundP wallet asksShake q) :
    IsQueryBoundP (decorateDisclosures plan wallet) asksShake q :=
  decorateDisclosures_bound plan wallet _ q (fun _ => id) budget

private theorem lowerMapM {A B : Type} (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (read : A → OracleComp Client B) (rawRead : A → OracleComp Raw B)
    (h : ∀ a log, lowerRaw (compileMarked secret sh (read a) log) = (fun b => (b,log)) <$> rawRead a)
    (xs : List A) (log : SigningLog) :
    lowerRaw (compileMarked secret sh (xs.mapM read) log) = (fun bs => (bs,log)) <$> xs.mapM rawRead := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,compileMarked_bind,lowerRaw_bind,h,bind_map_left,ih,map_bind,map_pure]
    rfl

theorem readDisclosureOctets_lowerRaw (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (credentials : List (List ByteArray)) (log : SigningLog) :
    lowerRaw (compileMarked secret sh (readDisclosureOctets credentials) log) =
      (fun values => (values,log)) <$> readDisclosureOctetsRaw credentials := by
  have one (word : ByteArray) (l : SigningLog) :
      lowerRaw (compileMarked secret sh (scalar (disclosureOctetsTag,word)) l) =
        (fun s => (s,l)) <$> (bbsScalarView <$> nativeExpand word disclosureOctetsTag) := by
    simp only [compile_scalar,lowerRaw,simulateQ_map,simulateQ_spec_query,Functor.map_map]
  exact lowerMapM secret sh _ _ (lowerMapM secret sh _ _ one) credentials log

/-- The lowered raw client finishes the same wallet run and keeps its exact
physical signing log. Its only continuation reads are the public map XMDs. -/
theorem decorateDisclosures_lowerRaw {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (secret : P256Scalar) (sh : ByteArray → Prefix128) (log : SigningLog) :
    lowerRaw (compileMarked secret sh (decorateDisclosures plan wallet) log) = (do
      let original ← lowerRaw (compileMarked secret sh wallet log)
      let values ← readDisclosureOctetsRaw (plan original.1)
      pure ((original.1,values),original.2)) := by
  simp only [decorateDisclosures,compileMarked_bind,lowerRaw_bind,readDisclosureOctets_lowerRaw,bind_map_left]
  rfl

private theorem fixedMapM {ι A B : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (read : A → OracleComp spec B) (value : A → B)
    (h : ∀ a, simulateQ impl (read a) = pure (value a)) (xs : List A) :
    simulateQ impl (xs.mapM read) = pure (xs.map value) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.mapM_cons,simulateQ_bind,h,ih,simulateQ_pure,pure_bind,List.map_cons]

theorem readDisclosureOctetsRaw_fixed (table : ByteArray → BindingDigest) (credentials : List (List ByteArray)) :
    simulateQ (Signing.Table.fixed table) (readDisclosureOctetsRaw credentials) = pure (disclosedScalarsAt table credentials) := by
  have one (word : ByteArray) : simulateQ (Signing.Table.fixed table) (bbsScalarView <$> nativeExpand word disclosureOctetsTag) =
      pure (disclosureOctetsAt table word) := by
    simp only [simulateQ_map,nativeExpand_fixed,map_pure,disclosureOctetsAt]
  exact fixedMapM _ _ _ (fixedMapM _ _ _ one) credentials

theorem decorateDisclosures_fixedClient {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) :
    fixedClient table sh (decorateDisclosures plan wallet) =
      (fun out => (out,disclosedScalarsAt table (plan out))) <$> fixedClient table sh wallet := by
  have one (word : ByteArray) : simulateQ (fixedClientImpl table sh) (scalar (disclosureOctetsTag,word)) =
      pure (disclosureOctetsAt table word) := by
    simp only [scalar,simulateQ_spec_query,fixedClientImpl,disclosureOctetsAt]
  have read (credentials : List (List ByteArray)) :
      simulateQ (fixedClientImpl table sh) (readDisclosureOctets credentials) = pure (disclosedScalarsAt table credentials) :=
    fixedMapM _ _ _ (fixedMapM _ _ _ one) credentials
  simp only [decorateDisclosures,fixedClient,simulateQ_bind,read,simulateQ_pure,pure_bind,map_eq_bind_pure_comp,
    Function.comp_def]

theorem decorateDisclosures_fixedRaw {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (secret : P256Scalar) (table : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) (log : SigningLog) :
    simulateQ (Signing.Table.fixed table) (lowerRaw (compileMarked secret sh (decorateDisclosures plan wallet) log)) =
      (fun z => ((z.1,disclosedScalarsAt table (plan z.1)),z.2)) <$>
        simulateQ (Signing.Table.fixed table) (lowerRaw (compileMarked secret sh wallet log)) := by
  simp only [decorateDisclosures_lowerRaw,simulateQ_bind,readDisclosureOctetsRaw_fixed,pure_bind,simulateQ_pure,
    map_eq_bind_pure_comp,Function.comp_def]

/-- Two occurrences of the same original byte string have the same scalar,
even across different credential rows. -/
theorem disclosedScalarsAt_repeated (table : ByteArray → BindingDigest) (credentials : List (List ByteArray))
    (i j k l : Nat) (word : ByteArray)
    (left : (credentials[i]?.bind fun row => row[j]?) = some word)
    (right : (credentials[k]?.bind fun row => row[l]?) = some word) :
    ((disclosedScalarsAt table credentials)[i]?.bind fun row => row[j]?) =
      ((disclosedScalarsAt table credentials)[k]?.bind fun row => row[l]?) := by
  have one (a b : Nat) : ((disclosedScalarsAt table credentials)[a]?.bind fun row => row[b]?) =
      ((credentials[a]?.bind fun row => row[b]?).map (disclosureOctetsAt table)) := by
    simp only [disclosedScalarsAt,List.getElem?_map]
    cases credentials[a]? <;> simp [List.getElem?_map]
  rw [one,one,left,right]

/-- The sampled-table assignments and the actual lazy execution have the
same distribution, retaining both original bytes and the original signing log. -/
theorem decorateDisclosures_public_execution {Out : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (plan : Out → List (List ByteArray)) (wallet : OracleComp Client Out) (secret : P256Scalar)
    (sh : ByteArray → Prefix128) (log : SigningLog) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (BbsWorldDraw limbs reps keys)) >>= fun z =>
        let table := bbsPublicFunction z
        (fun s => ((s.1,disclosedScalarsAt table (plan s.1)),s.2)) <$>
          simulateQ (Signing.Table.fixed table) (lowerRaw (compileMarked secret sh wallet log))) =ᵈ
      Prod.fst <$> runClient secret sh (decorateDisclosures plan wallet) log (fun _ => none) := by
  obtain ⟨footprint,bound⟩ := signedRaw_public_execution fits
    (lowerRaw (compileMarked secret sh (decorateDisclosures plan wallet) log))
  refine ⟨footprint,fun keys incl => ?_⟩
  simpa only [decorateDisclosures_fixedRaw,runClient] using bound keys incl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
