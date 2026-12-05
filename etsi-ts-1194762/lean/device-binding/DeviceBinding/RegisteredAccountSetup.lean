-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosureOctetsReplay
import DeviceBinding.DomainSetupBudget
import DeviceBinding.ProvisionedMultiEnrollmentGames

/-! # Register an OCTETS account on the same public table

The account's disclosed scalar is the actual OCTETS map of its registered
word. The setup resolves both this label and the issuer domain before any
credentials are issued. The account map inputs remain exterior in every
registered replay; there is no independently sampled scalar.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Read the account's raw OCTETS label and then the issuer domain. -/
def registeredAccountRead (word payload : ByteArray) : OracleComp RawSHA (BLSScalar × Nat) := do
  let b0 ← RawSHA.query (b0Key word disclosureOctetsTag)
  let b1 ← RawSHA.query (blockKey b0.val 1 disclosureOctetsTag)
  let b2 ← RawSHA.query (blockKey (b0.val ^^^ b1.val) 2 disclosureOctetsTag)
  let domain ← issuerDomainRead payload
  pure ((bbsScalarView (toFieldWord (output b1 b2)) : BLSScalar), domain)

/-- Both XMD expansions contribute three chronological SHA reads. -/
theorem registeredAccountRead_budget (word payload : ByteArray) :
    IsQueryBoundP (registeredAccountRead word payload) (fun _ => True) 6 := by
  have one (key : ByteArray) : IsQueryBoundP (RawSHA.query key : OracleComp RawSHA BindingDigest) (fun _ => True) 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  unfold registeredAccountRead
  exact isQueryBoundP_bind (one _) fun _ _ => isQueryBoundP_bind (one _) fun _ _ =>
    isQueryBoundP_bind (one _) fun _ _ => isQueryBoundP_bind (m := 0) (issuerDomainRead_budget payload)
      fun _ _ => isQueryBoundP_pure _ _ 0

/-- Exact, same-table values passed to the issuing service. -/
theorem registeredAccountRead_fixed (word payload : ByteArray) (table : ByteArray → BindingDigest) :
    run (registeredAccountRead word payload) table =
      ((disclosureOctetsAt table word : BLSScalar),
        bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))) := by
  rfl

/-- Recomputing the byte label in a replay gives the original registered label,
and the issuer domain remains the original one as well. -/
theorem registeredAccountRead_replay {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (word payload : ByteArray) (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps) :
    run (registeredAccountRead word payload) (sha (bbsOutside outside s) w) =
      run (registeredAccountRead word payload) outside := by
  rw [registeredAccountRead_fixed, registeredAccountRead_fixed, disclosureOctetsAt_replay fits, issuerDomain_replay fits]

/-- Run actual public account and domain registration before the continuation. -/
def provisionRegisteredAccount {A : Type} (word payload : ByteArray)
    (use : BLSScalar × Nat → OracleComp Raw A) : OracleComp Raw A := do
  let registered ← publicBbsReader (registeredAccountRead word payload)
  use registered

private theorem publicBbsReader_fixed {A : Type} (table : ByteArray → BindingDigest) (P : OracleComp RawSHA A) :
    simulateQ (Signing.Table.fixed table) (publicBbsReader P) = pure (run P table) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simpa [publicBbsReader, run, raw, simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed]
      using ih (table key)

/-- At fixed SHA replies registration passes the actual result read from that table. -/
theorem provisionRegisteredAccount_fixed {A : Type} (table : ByteArray → BindingDigest) (word payload : ByteArray)
    (use : BLSScalar × Nat → OracleComp Raw A) :
    simulateQ (Signing.Table.fixed table) (provisionRegisteredAccount word payload use) =
      simulateQ (Signing.Table.fixed table) (use (run (registeredAccountRead word payload) table)) := by
  simp only [provisionRegisteredAccount, simulateQ_bind, publicBbsReader_fixed, pure_bind]

/-- The actual registration queries and the continuation have the law of
one fixed public table. A registered schema reply, if present, remains on
that same table in all subsequent replays. -/
theorem provisionRegisteredAccount_public_execution {A : Type} {limbs reps : Nat}
    (fits : limbs*reps ≤ 65536) (word payload : ByteArray) (use : BLSScalar × Nat → OracleComp Raw A)
    (seed : Option (ProvisionedEnrollmentSeed limbs reps)) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ BbsWorldDraw limbs reps keys) >>= fun z =>
        let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes z.2)
        simulateQ (Signing.Table.fixed (sha (bbsOutside outside z.1.2) z.1.1))
          (use (run (registeredAccountRead word payload) outside))) =ᵈ
      Prod.fst <$> runPublic (provisionRegisteredAccount word payload use) (ProvisionedEnrollmentSeed.cache seed) := by
  let initial := ProvisionedEnrollmentSeed.cache seed
  obtain ⟨ft, law⟩ := signedRaw_public_execution_from fits (provisionRegisteredAccount word payload use) initial
  refine ⟨ft, fun keys incl => (EvalDistEq.trans ?_ (law keys incl))⟩
  apply _root_.EvalDistEq.bind_right
  intro z
  have tableEq : (fun k => (initial k).getD (bbsPublicFunction z k)) =
      sha (bbsOutside (ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes z.2)) z.1.2) z.1.1 := by
    cases seed with
    | none => rfl
    | some value =>
      rw [ProvisionedEnrollmentSeed.exterior,
        schemaCell_replayOutside fits _ _ _ value.address value.digest value.outsideBbs value.outsideDevice]
      funext k
      by_cases same : k = value.address
      · subst k
        simp [initial, ProvisionedEnrollmentSeed.cache]
      · simp only [initial, ProvisionedEnrollmentSeed.cache, Function.update_of_ne same, Option.getD_none]
        rfl
  rw [tableEq]
  simp only [provisionRegisteredAccount_fixed, registeredAccountRead_replay fits]
  exact EvalDistEq.rfl

section Registry

variable {width limbs L : Nat}

/-- Bob may use any distinct nonidentity device key and any separate signed
account value. This includes any different result of an honest OCTETS map. -/
abbrev OtherRegisteredAccount (Q : P256Point) (label : BLSScalar) :=
  OtherDeviceKey Q × {value : BLSScalar // value ≠ label}

/-- Alice's selector is the registered mapped word. Every other eligible key
and separate account value can be submitted directly to the real issuer. -/
def registeredAccountRegistry (Q : P256Point) (alice : DeviceEnrollment width Q)
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (label : BLSScalar) (selectorIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, selectorIndex ≠ deviceIndex j) :
    PresentationEnrollmentRegistry (Option (OtherRegisteredAccount Q label)) L width limbs where
  selectorIndex := selectorIndex
  selector
    | none => label
    | some other => other.2.val
  deviceIndex := deviceIndex
  selector_separate := separate
  publicKey
    | none => Q
    | some other => other.1.val
  enrollment
    | none => alice
    | some other => canonicalDeviceEnrollment width widthValid other.1.val other.1.property.1

theorem registeredAccountRegistry_separates (Q : P256Point) (alice : DeviceEnrollment width Q)
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (label : BLSScalar) (selectorIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, selectorIndex ≠ deviceIndex j) :
    (registeredAccountRegistry Q alice widthValid label selectorIndex deviceIndex separate).Separates none := by
  intro owner howner
  cases owner with
  | none => rfl
  | some other => exact (other.2.property howner).elim

end Registry
end DeviceBinding.SharedShaReplay.AuxiliaryCommon
