-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourUnforge
import DeviceBinding.MixedDecoration

/-! # Original-output four-slot unforgeability

The adversary returns the original parsed output. The verifier obtains its
four challenge answers on the existing logical mixed oracle, using the
same cache as the adversary. The socket reduction instead attaches these
four lookups to the adversary's output before verification. Rereading the
same addresses yields the cached answers and preserves the original
experiment, including its successful issuance log.
-/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Star Socket

set_option exponentiation.threshold 1024

variable {Out G1 PK Nonce E : Type} {L : Nat}

/-- Keep phase 1 unchanged. Append four genuine oracle lookups to phase 2
and retain the original output together with their answers. -/
def decorateOriginalUnforgeAdv (key : Fin 4 → Out → Key)
    (A : UnfAdv Key (FieldWord × E) BLSScalar G1 RawIssuerMessage Nonce Out PK L) :
    UnfAdv Key (FieldWord × E) BLSScalar G1 RawIssuerMessage Nonce
      (Out × (Fin 4 → FieldWord × E)) PK L where
  St := A.St
  phase1 := A.phase1
  phase2 st nonce := do
    let o ← A.phase2 st nonce
    let answers ← collectMixed (fun i => key i o)
    pure (o, answers)

theorem decorateOriginalUnforgeAdv_queryBound (key : Fin 4 → Out → Key)
    (A : UnfAdv Key (FieldWord × E) BLSScalar G1 RawIssuerMessage Nonce Out PK L)
    (q : Nat) (hq : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q) :
    ∀ st n, IsQueryBoundP ((decorateOriginalUnforgeAdv key A).phase2 st n)
      (· matches .inr _) (q + 4) := by
  intro st nonce
  refine isQueryBoundP_bind (hq st nonce) (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (collectMixed_queryBound (Device := E) (fun i => key i o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem collectMixed_roSteps [SampleableType E] {n : Nat}
    (key : Fin n → Key) :
    simulateQ roImpl (collectMixed (Device := E) key) = seqFin (fun i => roStep (key i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [collectMixed, seqFin, askMixed, simulateQ_bind, simulateQ_spec_query, roImpl,
      simulateQ_pure] at ih ⊢
    apply bind_congr
    intro answer
    rw [← ih]

variable {Tom : Type} {limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
variable [SampleableType Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)
variable (slotNonce : (i : Fin 4) → Stmt codec scalar i → Option ByteArray)
variable (disclosed : Out → List (Fin L × RawIssuerMessage))

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) codec scalar device order messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins

/-- Satisfying a record is a property of the original output. Challenge
answers are used in verification and play no role in the record test. -/
theorem sat_fourSlot_ignore_answers (o : Out) (a b : Fin 4 → Answer) (M : Fin L → RawIssuerMessage) :
    Sat X policy.encode (disclosed ∘ Prod.fst) M (o, a) =
      Sat X policy.encode (disclosed ∘ Prod.fst) M (o, b) := by
  have statements (i : Fin 4) : (S).stmt i (o, a) = (S).stmt i (o, b) := by
    fin_cases i <;> rfl
  have wires (p : Fin 3) : (X).wire p (o, a) = (X).wire p (o, b) := by
    fin_cases p <;> rfl
  simp only [Sat, Function.comp_apply, statements, wires]

open Classical in
/-- The original verifier receives the undecorated parsed output and reads its
four registered addresses. A win is acceptance for the issuing key and
sampled nonce without one successful issuance that satisfies all relations
and disclosures. -/
noncomputable def fourSlotOriginalRawUnforgeExp
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Out I.PK L) : ProbComp Bool := do
  let k ← I.keyGen
  let (st, cache, log) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 (I.pk k))).run ((fun _ => none), [])
  let nonce ← $ᵗ Nonce
  let (o, afterWallet) ← (simulateQ roImpl (A.phase2 st nonce)).run cache
  let (answers, _) ← (simulateQ roImpl (collectMixed (fun i => keys codec scalar device i o))).run afterWallet
  let accepts := nativeAccepts (profile := profile) codec scalar device order messageHash pg GT HT ok
    (fun _ => True) o (fun i => mixedReply (keys codec scalar device i o) (answers i))
  pure (decide (accepts = true ∧ (X).pkOf ((S).stmt 0 (o, answers)) = I.pk k ∧
    (∀ i, directNonce encodeNonce slotNonce i ((S).stmt i (o, answers)) nonce) ∧
    ¬ ∃ M ∈ log, Sat X policy.encode (disclosed ∘ Prod.fst) M (o, answers)))

/-- The actual original verifier and the socket verifier give exactly the same
game. The socket's second pass over the four verifier addresses is cached. -/
theorem fourSlotOriginalRawUnforgeExp_eq
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Out I.PK L) :
    fourSlotOriginalRawUnforgeExp codec scalar device order messageHash pg GT HT ok core plugins
      policy encodeNonce slotNonce disclosed A =
    fourSlotRawUnforgeExp codec scalar device order messageHash pg GT HT ok core plugins
      policy encodeNonce slotNonce disclosed (decorateOriginalUnforgeAdv (keys codec scalar device) A) := by
  classical
  simp only [fourSlotOriginalRawUnforgeExp, fourSlotRawUnforgeExp, unforgeExp, decorateOriginalUnforgeAdv,
    simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨st, cache, log⟩
  apply bind_congr
  intro nonce
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  rintro ⟨o, afterWallet⟩
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨answers, afterVerifier⟩ inSupport
  have cached := (collectMixed_run_support (fun i => keys codec scalar device i o) afterWallet inSupport).1
  have reread : (seqFin (fun i => roStep ((S).hashOf i (o, answers)))).run afterVerifier =
      pure (answers, afterVerifier) := by
    rw [← collectMixed_roSteps]
    exact collectMixed_run_cached _ _ _ (fun i => by rw [setting_hashOf]; exact cached i)
  simp only [reread, pure_bind, setting_accepts, nativeAccepts, decide_true, Bool.and_true]

variable [Fintype Nonce]

/-- Four decorator queries raise the original budget to `q₂ + 4`. The bound's
additional four verifier reads give `q₂ + 8` in the extraction term. The other
terms are the original socket's named reductions on that decorated adversary. -/
theorem fourSlotOriginalRawUnforgeability
    (injectiveNonce : Function.Injective encodeNonce)
    (hWired : (X).Wired) (hDomain : DomOK X)
    (hDisclosed : DisclosedOK X policy.encode (disclosed ∘ Prod.fst))
    (hIssued : IssLink X policy.encode policy.admits)
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Out I.PK L) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (fourSlotOriginalRawUnforgeExp codec scalar device order messageHash pg GT HT ok core plugins policy
      encodeNonce slotNonce disclosed A) ≤
      fourSlotRawUnforgeBound codec scalar device order messageHash pg GT HT ok core plugins policy disclosed
        (decorateOriginalUnforgeAdv (keys codec scalar device) A) q₁ (q₂ + 4) := by
  rw [fourSlotOriginalRawUnforgeExp_eq]
  exact fourSlotRawUnforgeability codec scalar device order messageHash pg GT HT ok core plugins
    policy encodeNonce slotNonce disclosed injectiveNonce hWired hDomain hDisclosed hIssued _
    q₁ (q₂ + 4) hq₁ (decorateOriginalUnforgeAdv_queryBound _ A q₂ hq₂)

end DeviceBinding.CanonicalFourSlot
