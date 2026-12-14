-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ScalarCollisionBound
import DeviceBinding.G9DeviceAliasCount

/-! Compare the two exact inner message addresses in a retained device replay.
The intervention targets the binding address, leaving all message reads
on the same original SHA. The two addresses may depend on that table. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star FieldCells
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

variable {A : Type} (dev : A → DeviceFrame) (P : OracleComp RawSHA A)
  {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)

private def messageBase (c : Words n) (k : ByteArray) : Option BindingDigest :=
  (locate C number k).map c

private def messageReplay (c : Words n) (key : ByteArray) (w : BindingDigest)
    (k : ByteArray) : Option BindingDigest :=
  if k = key then some w else messageBase C number c k

def deviceAddresses (c : Words n) (w : BindingDigest) :
    OracleComp RawSHA (ByteArray × ByteArray) := do
  let a ← simulateQ (trialPort (messageBase C number c)) P
  let left := (dev a).key.1
  let seed ← RawSHA.query left
  let key := bindingAddress seed (dev a).key.2
  let a' ← simulateQ (trialPort (messageReplay C number c key w)) P
  pure (left,(dev a').key.1)

private theorem deviceAddresses_budget {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (c : Words n) (w : BindingDigest) :
    IsQueryBoundP (deviceAddresses dev P C number c w) (fun _ => True) (2 * q + 1) := by
  rw [show 2*q+1 = q + (1+(q+0)) by omega]
  exact isQueryBoundP_bind (trialPort_budget P _ _ costP) fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
      isQueryBoundP_bind (trialPort_budget P _ _ costP) fun _ _ => isQueryBoundP_pure _ _ 0

private theorem deviceAddresses_exact (outside : PublicSHA)
    (c : Words n) (w : BindingDigest) :
    let a := run (deviceAddresses dev P C number c w) outside
    (a.1 ≠ a.2 ∧ outside a.1 = outside a.2) ↔ aliasTrial dev P (sha C number outside c) w := by
  have full : (fun k => (messageBase C number c k).getD (outside k)) = sha C number outside c := by
    funext k
    unfold messageBase sha
    cases locate C number k <;> rfl
  have next (key : ByteArray) :
      (fun k => (messageReplay C number c key w k).getD (outside k)) =
        Function.update (sha C number outside c) key w := by
    funext k
    by_cases h : k = key
    · simp [messageReplay,h]
    · simp only [messageReplay,h,ite_false,Function.update_of_ne h]
      exact congrFun full k
  let H := sha C number outside c
  have kept (x : DeviceFrame) : H x.key.1 = outside x.key.1 :=
    at_message C number outside c _ (registeredMessage_long _ _ _ x.nonceLen)
      (deviceMessageAddress_ne_binding _ _ _)
  have result : run (deviceAddresses dev P C number c w) outside =
      let x := dev (run P H)
      (x.key.1, (dev (run P (substitute H x.key w))).key.1) := by
    let a := run (simulateQ (trialPort (messageBase C number c)) P) outside
    let key := bindingAddress (outside (dev a).key.1) (dev a).key.2
    simp only [deviceAddresses, run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
    change ((dev a).key.1, (dev (run (simulateQ (trialPort (messageReplay C number c key w)) P)
      outside)).key.1) = _
    dsimp only [key,a]
    rw [trialPort_exact, full, trialPort_exact, next]
    change (_, (dev (run P (Function.update H (bindingAddress
      (outside (dev (run P H)).key.1) (dev (run P H)).key.2) w))).key.1) = _
    rw [← kept (dev (run P H))]
    rfl
  dsimp only
  rw [result]
  change _ ↔ aliasTrial dev P H w
  simp only [aliasTrial,kept]

def deviceTrialKeys : Finset ByteArray :=
  Finset.univ.biUnion (fun p : Words n × BindingDigest =>
    possibleQueryKeys (checkedAddresses (deviceAddresses dev P C number p.1 p.2)))

theorem aliasTrial_bound {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (K : Finset ByteArray) (covers : deviceTrialKeys dev P C number ⊆ K)
    (c : Words n) (w : BindingDigest) :
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[
      aliasTrial dev P (sha C number (extend K t) c) w] ≤ scalarBirthday q := by
  have footprint : AllQueriesSatisfy (checkedAddresses (deviceAddresses dev P C number c w))
      (· ∈ K) := by
    apply (allQueriesSatisfy_possibleQueryKeys _).mono
    intro k hk
    apply covers
    exact Finset.mem_biUnion.mpr ⟨(c,w),Finset.mem_univ _,hk⟩
  have bound := finiteRawCollision _ (deviceAddresses_budget dev P C number costP c w) K footprint
  exact (prEvent_mono _ _ _ (fun t h =>
    (deviceAddresses_exact dev P C number (extend K t) c w).mpr h)).trans bound

/-- The selected word need not itself be uniform. First charge centres
with many collisions in the original experiment. On all other centres
use the same first-accepting comparison and no extra runs. -/
theorem deviceAlias_bound (registered : ∀ a, Alias.Registered (dev a).tail)
    {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (K : Finset ByteArray) (covers : deviceTrialKeys dev P C number ⊆ K)
    (msg : A → Fin 3 → ByteArray) (s : ∀ t, Selection C (extend K t) dev)
    (score : A → Bool) (cut : ℕ) :
    Pr{let tz ← (do let t ← $ᵗ (↥K → BindingDigest)
                    let z ← joint C number (extend K t) msg dev (s t) P score
                    pure (t,z))}[DeviceAlias C number (extend K tz.1) dev tz.2] ≤
      (((q+4 : ℕ) : ℝ≥0∞) * (cut + 1 : ℕ)) / Fintype.card BindingDigest +
      ((Fintype.card BindingDigest : ℝ≥0∞) * scalarBirthday q / (cut + 1 : ℕ)) :=
  averageTrials_le (fun t => joint C number (extend K t) msg dev (s t) P score)
    (fun t => DeviceAlias C number (extend K t) dev)
    (fun t c => manyAliasTrials dev P (sha C number (extend K t) c) cut)
    (fun t => deviceAlias_cut dev P C number _ msg (s t) score registered costP cut)
    (fun c => manyTrials_le (fun t => aliasTrial dev P (sha C number (extend K t) c)) cut
      (aliasTrial_bound dev P C number costP K covers c))

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
