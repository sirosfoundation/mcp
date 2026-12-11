-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalSearchCollision

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {L limbs N S T U V honest : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Row" => LayoutRow base × WalletLog honest
variable (p : Profile) (fits : base.transfer.bc ≤ 256) (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)



/-- Appending the physical collision probes leaves the original output law
unchanged for every initial cache. The probes can extend the final cache. -/
theorem registeredFieldB0Report_erases {A : Type} (P : OracleComp Raw A) (rows : A → List Row)
    (initial : SharedShaXmd.Cache) (S T U V : Nat) :
    (Prod.fst <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base P rows p S T U V) initial) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial := by
  simp only [registeredFieldB0Report,Signing.Table.run,simulateQ_bind,StateT.run_bind,map_bind,Functor.map_map]
  rw [map_eq_bind_pure_comp]
  apply _root_.EvalDistEq.bind_right
  intro z
  simp only [simulateQ_map,StateT.run_map,Functor.map_map,Function.comp_def]
  exact OracleComp.EvalDistEq.map_const _ _

/-- Average search, prior-pin and physical collision probabilities over the
same reached prefix. A prefix outside the support needs no conditional bound. -/
private theorem avgSearch {B A : Type} (draw : ProbComp B) (report : B → ProbComp (A × Bool))
    (pins : B → ProbComp Bool) (miss : A → Prop) (loss : ENNReal)
    (bound : ∀ b ∈ support draw, Pr{let z ← report b}[miss z.1] ≤ loss +
      Pr{let x ← pins b}[x = true] + Pr{let z ← report b}[z.2 = true]) :
    Pr{let z ← draw >>= report}[miss z.1] ≤ loss +
      Pr{let x ← draw >>= pins}[x = true] + Pr{let z ← draw >>= report}[z.2 = true] := by
  let _ : MeasurableSpace B := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete]
  refine (MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support draw bound)).trans ?_
  rw [MeasureTheory.lintegral_add_left (by intro a _; exact trivial),MeasureTheory.lintegral_add_left measurable_const,
    MeasureTheory.lintegral_const]
  exact add_le_add (add_le_add (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) le_rfl) le_rfl

/-- Prefix and rows have a single physical SHA history. Once a prior-address
test bounds the reached conditional pin event, physical field collisions
are fully paid by the executed SHA allowance, including pre-nonce reads. -/
theorem physicalSearch_afterPrefix {B : Type} (setup : OracleComp Raw B) (tail : B → OracleComp Raw (List Row))
    (S T U V qPrefix qRows : Nat) (pins : B × SharedShaXmd.Cache → ProbComp Bool)
    (prefixBudget : IsQueryBoundP setup rawShaQuery qPrefix)
    (rowsBudget : ∀ b ∈ support setup, IsQueryBoundP (tail b) rawShaQuery qRows)
    (loss : ENNReal)
    (bound : ∀ b ∈ support (runPublic setup (fun _ => none)),
      let report := Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (tail b.1) id p S T U V) b.2
      Pr{let z ← report}[rowsSearchMiss base p fits check z.1 S T U V] ≤
        loss + Pr{let x ← pins b}[x = true] + Pr{let z ← report}[z.2 = true]) :
    let Q := qPrefix + qRows + registeredFieldB0Extra p U
    Pr{let rows ← (Signing.Table.run (fun _ => $ᵗ BindingDigest) (setup >>= tail) (fun _ => none))}[
      rowsSearchMiss base p fits check rows S T U V] ≤
      loss + Pr{let x ← runPublic setup (fun _ => none) >>= pins}[x = true] +
        ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro Q
  have erase := (registeredFieldB0Report_erases base p (setup >>= tail) id (fun _ => none) S T U V).prEvent_eq
    (fun rows => rowsSearchMiss base p fits check rows S T U V)
  rw [prEvent_map,registeredFieldB0Report_afterPrefix] at erase
  rw [← erase]
  exact (avgSearch _ _ pins (fun rows => rowsSearchMiss base p fits check rows S T U V) loss bound).trans (add_le_add le_rfl
    (registeredFieldB0Report_afterPrefix_birthday base setup tail id p S T U V qPrefix qRows prefixBudget rowsBudget))

end DeviceBinding.AnonymousEnrollment.Search
