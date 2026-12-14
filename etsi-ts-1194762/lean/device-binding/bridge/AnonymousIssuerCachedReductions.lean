-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerCachedTrace

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration

namespace IssuerBridge
variable {honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (b : Session L limbs N honest controlled Nonce State) (p : Profile) (S T U V : Nat)
variable (keys : Fin honest → EnrollmentSecret) (initial : SharedShaXmd.Cache)
local notation "E" => RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled
local notation "Ctx" => PublicPrefix b.schema b.I.PK BlsG1 State honest controlled
local notation "GP" => unifSpec + SignSpec BLSScalar BlsG1 L
local notation "Pub" => (honestPublicKey ∘ keys)
local notation "Log" => List (Fin L → BLSScalar)
local notation "Shot" => (Option Ctx × ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead))
local notation "Trace" => b.I.K × Option E × Log


local notation "F" => registeredIssuerForgeChoice b.spec b.I b.v b.schema p S T U V b.valid b.check
local notation "K" => registeredIssuerKeyChoice b.spec b.I b.v b.schema p S T U V b.valid b.check

noncomputable def forger (pk : b.I.PK) := F <$> produce b p S T U V keys initial pk
noncomputable def keyer (pk : b.I.PK) := K <$> produce b p S T U V keys initial pk

private theorem coins_free {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P GP) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind,liftComp_query,← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- Preloaded public cells and local simulations do not produce signing
queries. Both reductions use the same issuer challenge program. -/
theorem signing_budget (pk : b.I.PK) (q : Nat)
    (calls : ∀ pk owners, IsQueryBoundP (b.pre pk owners) (fun t => t.isRight = true) q) :
    IsQueryBoundP (forger b p S T U V keys initial pk) (fun t => t.isRight = true) q ∧
    IsQueryBoundP (keyer b p S T U V keys initial pk) (fun t => t.isRight = true) q := by
  unfold forger keyer
  rw [isQueryBoundP_map_iff,isQueryBoundP_map_iff]
  apply and_self_iff.mpr
  have hp := RegisteredIssuer.publicPrefixLabeledLiveGame_signBudget b.I b.schema b.choose b.pre
    Pub pk (replayAddress 0) q calls ((initial,fun _ => none),[])
  exact isQueryBoundP_bind (n := q) (m := 0) hp
    (fun z _ => coins_free (L := L) (following b p S T U V keys z))

def forgeWin (t : Trace) : Prop :=
  let f := F t.2.1
  SigEq b.v.core.sg (b.I.dom (b.I.pk t.1)) (b.I.sk t.1) f.1 f.2.1 f.2.2 ∧ f.1 ∉ t.2.2

private theorem forgeAdv :
    adv (forgeExp b.I b.v.core.sg (forger b p S T U V keys initial)) =
      Pr{let z ← trace b p S T U V keys initial}[forgeWin b p S T U V z] := by
  unfold adv
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr
    (trace b p S T U V keys initial) (fun t => pure (decide (forgeWin b p S T U V t)))
    _ (fun _ => by simp))
  unfold trace forgeExp forger
  congr 2
  rw [bind_assoc]
  apply bind_congr
  intro k
  rw [simulateQ_map,StateT.run_map]
  simp only [bind_assoc,bind_map_left,pure_bind]
  apply bind_congr
  intro z
  let f := F z.1
  by_cases h : SigEq b.v.core.sg (b.I.dom (b.I.pk k)) (b.I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ z.2 <;> simp [forgeWin,f,h]

private theorem keyAdv :
    adv (keyExp b.I (keyer b p S T U V keys initial)) =
      Pr{let z ← trace b p S T U V keys initial}[K z.2.1 = b.I.sk z.1] := by
  unfold adv
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr
    (trace b p S T U V keys initial) (fun t => pure (decide (K t.2.1 = b.I.sk t.1)))
    _ (fun _ => by simp))
  unfold trace keyExp keyer
  congr 2
  rw [bind_assoc]
  apply bind_congr
  intro k
  rw [simulateQ_map,StateT.run_map]
  simp only [bind_assoc,bind_map_left,pure_bind]

def issuerBreak (out : Option (b.I.K × E)) :=
  RegisteredIssuerForgeEvent b.spec b.I b.v b.schema p S T U V b.valid b.check out ∨
  RegisteredIssuerKeyEvent b.spec b.I b.v b.schema p S T U V b.valid b.check out

/-- Both issuer alternatives on the keyed physical evidence are bounded
for every initial table. The successful signing log is read back from
the same execution. This is a pointwise inequality at the public prefix,
not an assertion that the suffix has an empty-table law. -/
theorem issuer_break_le :
    Pr{let out ← keyed b p S T U V keys initial}[issuerBreak b p S T U V out] ≤
      adv (forgeExp b.I b.v.core.sg (forger b p S T U V keys initial)) +
      adv (keyExp b.I (keyer b p S T U V keys initial)) := by
  rw [(keyed_trace b p S T U V keys initial).prEvent_eq,prEvent_map,forgeAdv,keyAdv]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono_of_support
  intro t seen bad
  cases h : t.2.1 with
  | none => simp [issuerBreak,h,RegisteredIssuerForgeEvent,RegisteredIssuerKeyEvent] at bad
  | some e =>
    have hist := trace_history b p S T U V keys initial t seen e h
    simpa [issuerBreak,forgeWin,h,RegisteredIssuerForgeEvent,RegisteredIssuerKeyEvent,hist] using bad
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
