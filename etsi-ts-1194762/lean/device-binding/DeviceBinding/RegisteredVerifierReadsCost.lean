-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredVerifierReads

/-! # Exact raw-port costs of the native registered verifier observation -/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket Star

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

private theorem verifierClient_bind {A B : Type} (P : OracleComp Client A) (next : A → OracleComp Client B) :
    verifierClient (P >>= next) = verifierClient P >>= fun
      | none => pure none
      | some a => verifierClient (next a) := by
  induction P using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    change verifierClient (next a) = (pure (some a) : OracleComp VerifierReads (Option A)) >>= _
    rw [pure_bind]
  | query_bind q cont ih =>
    rcases q with p | ((k | ⟨dst,msg⟩) | k)
    · rfl
    · simp only [bind_assoc]
      exact bind_congr ih
    · simp only [bind_assoc]
      exact bind_congr ih
    · simp only [bind_assoc]
      exact bind_congr ih

/-- The selected raw-port predicate, allowing SHA, SHAKE, or both. -/
def verifierCost (countSha countShake : Bool) : VerifierReads.Domain → Prop
  | .inl _ => countSha = true
  | .inr _ => countShake = true

instance (countSha countShake : Bool) : DecidablePred (verifierCost countSha countShake)
  | .inl _ => inferInstanceAs (Decidable (countSha = true))
  | .inr _ => inferInstanceAs (Decidable (countShake = true))

variable (countSha countShake : Bool)
local notation "counts" => verifierCost countSha countShake
local notation "sCost" => countSha.toNat
local notation "kCost" => countShake.toNat

private theorem sha_query (key : ByteArray) :
    IsQueryBoundP ((VerifierReads.query (.inl key)) : OracleComp VerifierReads BindingDigest) counts sCost := by
  apply (isQueryBoundP_query_iff _ _ _).2
  intro h
  simp [verifierCost] at h
  simp [h]

private theorem shake_query (key : ByteArray) :
    IsQueryBoundP ((VerifierReads.query (.inr key)) : OracleComp VerifierReads Prefix128) counts kCost := by
  apply (isQueryBoundP_query_iff _ _ _).2
  intro h
  simp [verifierCost] at h
  simp [h]

private theorem expand_bound (msg dst : ByteArray) :
    IsQueryBoundP (verifierExpand msg dst) counts (3*sCost) := by
  unfold verifierExpand
  rw [show 3*sCost = sCost + (sCost + sCost) by omega]
  apply isQueryBoundP_bind (sha_query countSha countShake _)
  intro b0 _
  apply isQueryBoundP_bind (sha_query countSha countShake _)
  intro b1 _
  exact isQueryBoundP_bind (m := 0) (sha_query countSha countShake _) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem bind_budget {A B : Type} (P : OracleComp Client A) (next : A → OracleComp Client B)
    (n m : Nat) (first : IsQueryBoundP (verifierClient P) counts n)
    (rest : ∀ a, IsQueryBoundP (verifierClient (next a)) counts m) :
    IsQueryBoundP (verifierClient (P >>= next)) counts (n+m) := by
  rw [verifierClient_bind]
  apply isQueryBoundP_bind first
  rintro (_ | a) _
  · exact isQueryBoundP_pure _ _ _
  · exact rest a

private theorem clientSha_bound (key : ByteArray) : IsQueryBoundP (verifierClient (SharedShaReplay.sha key)) counts sCost :=
  isQueryBoundP_bind (m := 0) (sha_query countSha countShake _) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem clientShake_bound (key : ByteArray) : IsQueryBoundP (verifierClient (shake128 key)) counts kCost :=
  isQueryBoundP_bind (m := 0) (shake_query countSha countShake _) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem clientScalar_bound (key : InnerDigestNative.ScalarKey) :
    IsQueryBoundP (verifierClient (scalar key)) counts (3*sCost) :=
  isQueryBoundP_bind (m := 0) (expand_bound countSha countShake key.2 key.1) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem derivation_bound (call : DerivationCall) :
    IsQueryBoundP (verifierClient (derivation call)) counts (match call with
      | .sha256 _ => sCost
      | .shake128 _ => kCost
      | .xmd _ _ => 3*sCost) := by
  cases call with
  | sha256 key =>
    rw [derivation, map_eq_bind_pure_comp]
    exact bind_budget countSha countShake _ _ _ 0 (clientSha_bound countSha countShake _) (fun _ => isQueryBoundP_pure _ _ 0)
  | shake128 key =>
    rw [derivation, map_eq_bind_pure_comp]
    exact bind_budget countSha countShake _ _ _ 0 (clientShake_bound countSha countShake _) (fun _ => isQueryBoundP_pure _ _ 0)
  | xmd msg dst =>
    simp only [derivation, nativeExpand, expand, raw]
    rw [show 3*sCost = sCost+(sCost+sCost) by omega]
    apply bind_budget countSha countShake _ _ _ _ (clientSha_bound countSha countShake _)
    intro b0
    apply bind_budget countSha countShake _ _ _ _ (clientSha_bound countSha countShake _)
    intro b1
    exact bind_budget countSha countShake _ _ _ 0 (clientSha_bound countSha countShake _) (fun _ => isQueryBoundP_pure _ _ 0)

private theorem seqFin_budget {A : Type} {n : Nat} (P : Fin n → OracleComp Client A)
    (cap : Nat) (bounded : ∀ i, IsQueryBoundP (verifierClient (P i)) counts cap) :
    IsQueryBoundP (verifierClient (seqFin P)) counts (n*cap) := by
  induction n with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    rw [seqFin, Nat.succ_mul, Nat.add_comm (n*cap) cap]
    apply bind_budget countSha countShake _ _ _ _ (bounded 0)
    intro _
    exact bind_budget countSha countShake _ _ _ 0 (ih _ (fun i => bounded i.succ))
      (fun _ => isQueryBoundP_pure _ _ 0)

/-- Separate PA checks every one of its 128 first-message rounds with an
independent three-call XMD expansion. The shared-bit profile omits them. -/
def nativePaQueries : Profile → Nat
  | .separatePA => 384
  | .sharedBit => 0

private theorem verifierWords_bound (p : Profile) (limbs reps : Nat) (digest : BindingDigest) :
    IsQueryBoundP (verifierClient (verifierWords p limbs reps digest)) counts
      ((limbs*reps + 6 + nativePaQueries p)*sCost+kCost) := by
  unfold verifierWords
  rw [show (limbs*reps + 6 + nativePaQueries p)*sCost+kCost =
    limbs*(reps*sCost)+(kCost+(nativePaQueries p*sCost+(3*sCost+3*sCost))) by ring]
  apply bind_budget countSha countShake _ _ _ _ (seqFin_budget countSha countShake _ (reps*sCost) (fun j =>
    seqFin_budget countSha countShake _ sCost (fun i => derivation_bound countSha countShake
      (derivationAddress digest (.inl (j,i))))))
  intro transfers
  apply bind_budget countSha countShake _ _ _ _ (derivation_bound countSha countShake
    (derivationAddress (limbs := limbs) (reps := reps) digest (.inr (.inr (.inr (.inl ()))))))
  intro bits
  have remaining (pa : SMRound → FieldWord) : IsQueryBoundP (verifierClient (do
      let onCurve ← derivation (derivationAddress (limbs := limbs) (reps := reps) digest (.inr (.inl ())))
      let link ← derivation (derivationAddress (limbs := limbs) (reps := reps) digest (.inr (.inr (.inl ()))))
      pure (fun
        | .inl (j,t) => transfers j t
        | .inr (.inl ()) => onCurve
        | .inr (.inr (.inl ())) => link
        | .inr (.inr (.inr (.inl ()))) => bits
        | .inr (.inr (.inr (.inr i))) => pa i : RawDeviceDerivations limbs reps))) counts (3*sCost+3*sCost) := by
    apply bind_budget countSha countShake _ _ _ _ (derivation_bound countSha countShake
      (derivationAddress (limbs := limbs) (reps := reps) digest (.inr (.inl ()))))
    intro onCurve
    exact bind_budget countSha countShake _ _ _ 0 (derivation_bound countSha countShake
      (derivationAddress (limbs := limbs) (reps := reps) digest (.inr (.inr (.inl ())))))
      (fun _ => isQueryBoundP_pure _ _ 0)
  cases p with
  | sharedBit =>
    simp only [nativePaQueries, Nat.zero_mul, Nat.zero_add, pure_bind]
    convert remaining (fun _ => 0) using 3
    funext onCurve
    apply bind_congr
    intro link
    congr 1
  | separatePA =>
    rw [show nativePaQueries Profile.separatePA*sCost = 128*(3*sCost) by simp [nativePaQueries,← Nat.mul_assoc]]
    exact bind_budget countSha countShake _ _ _ _ (seqFin_budget countSha countShake _ (3*sCost)
      (fun i => derivation_bound countSha countShake (derivationAddress (limbs := limbs) (reps := reps)
        digest (.inr (.inr (.inr (.inr i))))))) remaining

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Three scalar expansions, two binding reads, the transfer rows, two
device-field expansions, optional PA and exactly one SHAKE bit read. -/
theorem registeredVerifierReads_cost (parsed : ParsedBindingTail pg v) (out : Out) :
    IsQueryBoundP (registeredVerifierReads (profile := profile) pg v parsed out) counts
      ((limbs*cfg.reps + 17 + nativePaQueries profile)*sCost+kCost) := by
  unfold registeredVerifierReads observe
  rw [show (limbs*cfg.reps + 17 + nativePaQueries profile)*sCost+kCost =
    3*(3*sCost)+(sCost+(sCost+((limbs*cfg.reps + 6 + nativePaQueries profile)*sCost+kCost))) by ring]
  apply bind_budget countSha countShake _ _ _ _ (seqFin_budget countSha countShake _ (3*sCost)
    (fun i => clientScalar_bound countSha countShake (registeredScalarAddress pg v i out)))
  intro scalars
  apply bind_budget countSha countShake _ _ _ _ (clientSha_bound countSha countShake _)
  intro inner
  apply bind_budget countSha countShake _ _ _ _ (clientSha_bound countSha countShake _)
  intro root
  exact bind_budget countSha countShake _ _ _ 0 (verifierWords_bound countSha countShake profile limbs cfg.reps root)
    (fun _ => isQueryBoundP_pure _ _ 0)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registeredVerifierReads_publicBudget (parsed : ParsedBindingTail pg v) (out : Out) :
    IsQueryBoundP (registeredVerifierReads (profile := profile) pg v parsed out) (fun _ => True)
      (limbs*cfg.reps + 18 + nativePaQueries profile) := by
  have cap := registeredVerifierReads_cost true true pg v (profile := profile) parsed out
  have exactCap : IsQueryBoundP (registeredVerifierReads (profile := profile) pg v parsed out)
      (verifierCost true true) (limbs*cfg.reps + 18 + nativePaQueries profile) := by
    rw [show limbs*cfg.reps + 18 + nativePaQueries profile =
      (limbs*cfg.reps + 17 + nativePaQueries profile)*true.toNat + true.toNat by simp; omega]
    exact cap
  apply IsQueryBoundP.of_imp _ exactCap
  intro t _
  cases t <;> rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
