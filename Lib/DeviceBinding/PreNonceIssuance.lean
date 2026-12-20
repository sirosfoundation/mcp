-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationIssuerLog

/-! # Restricted successful issuance before the public presentation nonce

The pre-issuance adversary sees the public issuer and enrolled device keys. It
can choose all signed scalars subject to the actual registered device values in
the schema's fixed order. The underlying issuer sees the admitted messages and
logs just its successful replies. The issuer phase has no presentation challenge
queries. The later uniform nonce is given to a separate presentation
continuation. No nonce-binding property is inferred from this sampling order.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket

set_option exponentiation.threshold 1024

/-- The issued attribute must contain the device values at the registered signed indexes. -/
def matchesIssuedDeviceValues {L limbs : Nat} (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (m : Fin L → BLSScalar) : Bool :=
  decide (List.ofFn (fun j => (m (signedIndex j)).val) = issuedLimbs)

section Issuer

variable {G1 State : Type} {L limbs : Nat}
variable (I : Issuer BLSScalar G1 L) (k : I.K)

/-- Every admitted signing call runs the ordinary issuer game oracle. -/
def singleEnrollmentSignImpl (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat) :
    QueryImpl (unifSpec + SignSpec BLSScalar G1 L) (StateT (List (Fin L → BLSScalar)) ProbComp) :=
  fun query =>
    match query with
    | .inl n => signImpl I k (.inl n)
    | .inr m =>
        if matchesIssuedDeviceValues signedIndex issuedLimbs m then signImpl I k (.inr m) else pure none

/-- Every logged vector satisfied the issuance policy and received a signature. -/
theorem singleEnrollmentSignImpl_supported
    (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (p : OracleComp (unifSpec + SignSpec BLSScalar G1 L) State) :
    ∀ initial, (∀ m ∈ initial, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome) →
    ∀ z ∈ support ((simulateQ (singleEnrollmentSignImpl I k signedIndex issuedLimbs) p).run initial),
      ∀ m ∈ z.2, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro initial hinit z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact hinit
  | query_bind t next ih =>
      intro initial hinit z hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hz⟩ := hz
      refine ih step.1 step.2 ?_ z hz
      cases t with
      | inl n =>
          simp only [singleEnrollmentSignImpl, signImpl, StateT.run_lift, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hstep
          obtain ⟨coin, _, rfl⟩ := hstep
          exact hinit
      | inr m =>
          cases hallow : matchesIssuedDeviceValues signedIndex issuedLimbs m
          · simp only [singleEnrollmentSignImpl, hallow, Bool.false_eq_true, ite_false, StateT.run_pure,
              support_pure, Set.mem_singleton_iff] at hstep
            subst step
            exact hinit
          · cases hsign : I.sign k m with
            | none =>
                simp only [singleEnrollmentSignImpl, hallow, ite_true, signImpl, hsign, StateT.run_pure,
                  support_pure, Set.mem_singleton_iff] at hstep
                subst step
                exact hinit
            | some sig =>
                simp only [singleEnrollmentSignImpl, hallow, ite_true, signImpl, hsign, StateT.run_bind,
                  StateT.run_modify, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hstep
                subst step
                intro value hv
                rcases List.mem_cons.mp hv with rfl | hv
                · exact ⟨hallow, by simp only [hsign, Option.isSome_some]⟩
                · exact hinit value hv

/-- Label only the vectors returned by the real issuer log with the fixed registered point
    and the issuer's public domain. The full scalar vectors are kept. -/
def enrolledIssuerLog (Q : P256Point) (log : List (Fin L → BLSScalar)) : List (PresentationIssuance L) :=
  log.map (fun m => ⟨Q, I.dom (I.pk k), m⟩)

theorem enrolledIssuerLog_unissued_iff (Q : P256Point) (log : List (Fin L → BLSScalar))
    (m : Fin L → BLSScalar) :
    (¬ ∃ r ∈ enrolledIssuerLog I k Q log, r.domain = I.dom (I.pk k) ∧ r.messages = m) ↔ m ∉ log := by
  constructor
  · intro hn hmem
    exact hn ⟨⟨Q, I.dom (I.pk k), m⟩, List.mem_map.mpr ⟨m, hmem, rfl⟩, rfl, rfl⟩
  · intro hn ⟨r, hr, _, he⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact hn (he ▸ hv)

variable {Nonce : Type} [SampleableType Nonce]

/-- Run public pre-issuance against the actual issuing key, then sample the verifier nonce. -/
noncomputable def preNonceDraw (Q : P256Point) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State) :
    ProbComp ((State × List (Fin L → BLSScalar)) × Nonce) := do
  let z ← (simulateQ (singleEnrollmentSignImpl I k signedIndex issuedLimbs) (pre (I.pk k) Q)).run []
  let nonce ← $ᵗ Nonce
  pure (z, nonce)

theorem preNonceDraw_supported (Q : P256Point) (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (z : (State × List (Fin L → BLSScalar)) × Nonce)
    (hz : z ∈ support (preNonceDraw I k Q signedIndex issuedLimbs pre)) :
    ∀ m ∈ z.1.2, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome := by
  simp only [preNonceDraw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨preOut, hpre, nonce, _, rfl⟩ := hz
  exact singleEnrollmentSignImpl_supported I k signedIndex issuedLimbs (pre (I.pk k) Q) []
    (by simp) preOut hpre

end Issuer

section Scope

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (k : I.K) (pg : PedGens G1)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (core : ScalarCorePort (scalar 0) I pg)

/-- For every successful pre-issuance record, the exact policy and EV-3 readback
    identify the signed values with the one enrolled key. -/
theorem enrolledIssuerLog_scope {Q : P256Point} (enrollment : DeviceEnrollment cfg.bx Q)
    (log : List (Fin L → BLSScalar)) (signedIndex : Fin limbs → Fin L)
    (hlog : ∀ m ∈ log, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true)
    (o : Out) (hlen : (core.committedIndexes ((scalar 0).statement o)).length = coreCount)
    (hposition : ∀ j, (core.committedIndexes ((scalar 0).statement o))[(codec.request.corePosition j).val]'
      (by simpa only [hlen] using (codec.request.corePosition j).isLt) = signedIndex j) :
    SingleEnrollmentIssuances (codec := codec) scalar pg core enrollment (enrolledIssuerLog I k Q log) o := by
  intro r hr _
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  apply issuanceAgrees_of_ev3 (codec := codec) scalar pg core enrollment o _ signedIndex hlen hposition rfl
  exact of_decide_eq_true (hlog m hm)

end Scope
end DeviceBinding.CanonicalFourSlot
