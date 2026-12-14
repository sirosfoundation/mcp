-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerCachedProjections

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


set_option quotPrecheck false
local notation "Stage" => ((Option (Ctx × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "KStage" => ((Option ((b.I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "start" => registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys
local notation "ordinary" => registeredSearchSetupRaw b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys (fun _ => [])
local notation "flags" => (Option (b.I.K × E) × Bool × Bool × Bool)
local notation "choice" => (fun (_ : b.I.PK) (_ : ByteArray) => b.check)

local notation "R" => LayoutRow b.spec × WalletLog honest
local notation "native" => MultiUser.run keys (play b p S T U V Pub) (fun _ => [])
local notation "after" => registeredSearchAfter b.spec b.I b.v b.parsed b.req b.source b.schema
  b.wallet b.encode keys p S T U V
local notation "comparisons" => registeredComparisonList b.spec b.I b.v b.parsed b.schema
  (fun n => (b.encode n).val) p b.valid S T U V choice
local notation "label" => replayAddress 0


/-- The selected relation outputs are public maps of the original
registered rows and evidence. They consume no issuer secret or extra
query to the installation. -/
noncomputable def reductions : ENNReal :=
  let Z := Signing.Table.run (fun _ => $ᵗ BindingDigest) native initial
  let RX := relations b p S T U V
  let gs := allGens b.v.core.sg b.spec.pedersen
  adv (forgeExp b.I b.v.core.sg (forger b p S T U V keys initial)) +
  adv (keyExp b.I (keyer b p S T U V keys initial)) +
  (adv (relExp gs ((fun z => (RX z.1).1) <$> Z)) +
   (adv (relExp [tomGT,tomHT] ((fun z => (RX z.1).2.1) <$> Z)) +
    adv (relExp gs ((fun z => (RX z.1).2.2) <$> Z))))

private theorem rel_adv {F G X : Type} [Field F] [AddCommGroup G] [Module F G]
    (gens : List G) (draw : ProbComp X) (out : X → List F) :
    adv (relExp gens (out <$> draw)) = Pr{let x ← draw}[IsGenRel gens (out x)] := by
  unfold adv relExp
  rw [bind_map_left]
  exact Socket.prEvent_bind_pure_congr _ _ _ (fun _ => rfl)

theorem ticket_le :
    Pr{let q ← keyed b p S T U V keys initial}[ticket b p S T U V q] ≤
      reductions b p S T U V keys initial := by
  refine le_trans (prEvent_or_le _ (issuerBreak b p S T U V)
      (fun q => otherBreaks b p S T U V (q.map Prod.snd))) ?_
  unfold reductions
  refine add_le_add (issuer_break_le b p S T U V keys initial) ?_
  rw [←prEvent_map,keyed_project,prEvent_map,rel_adv,rel_adv,rel_adv]
  exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _))

/-- Distributional transfer across all auxiliary probes. -/
theorem report_cost (prior : List PrefixHashRead) :
    Pr{let z ← reported b p S T U V keys initial prior}[catches b p S T U V z] ≤
      reductions b p S T U V keys initial +
      ((Pr{let z ← both b p S T U V keys initial prior}[z.2.1 = true] +
        Pr{let z ← both b p S T U V keys initial prior}[z.2.2 = true]) +
        Pr{let hit ← selected b p S T U V keys initial}[hit = true]) := by
  let pub := reported b p S T U V keys initial prior
  have ticketEq := (report_keyed b p S T U V keys initial prior).prEvent_eq (ticket b p S T U V)
  have bothP := (report_both b p S T U V keys initial prior).prEvent_eq (fun z => z.1 = true)
  have bothF := (report_both b p S T U V keys initial prior).prEvent_eq (fun z => z.2 = true)
  have sel := (report_selected b p S T U V keys initial prior).prEvent_eq (fun z => z = true)
  simp only [prEvent_map] at ticketEq bothP bothF sel
  rw [←bothP,←bothF,←sel,add_assoc]
  refine le_trans (prEvent_or_le pub (fun z => ticket b p S T U V z.1) _) ?_
  rw [ticketEq]
  exact add_le_add ((prEvent_mono _ _ _ (fun q h =>
    (augment_keeps b p S T U V prior q).2.mp h)).trans (ticket_le b p S T U V keys initial))
    ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))

variable {root : BbsEphRequest limbs N L}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (d : Deployment root Nonce GT) (t : Parameters) (ports : d.PortsFor)
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "c" => (d.session t ports p choose pre wallet)
local notation "Row" => LayoutRow (c).spec × WalletLog honest
local notation "Ctx₀" => PublicPrefix (c).schema (c).I.PK BlsG1 State honest controlled
local notation "Ev" => RegisteredEvidence (c).schema (c).spec (c).I.PK Nonce honest controlled


/-- Conditional only on the setup and the device keys. No conditioning on
issuer success, verifier acceptance, a particular transcript or a replay.
The numeric public-table estimates must be averaged over the actual setup
before being applied. -/
theorem residual_at_cache (fit : limbs*root.transfer.reps ≤ 65536)
    (prior : List PrefixHashRead) (ok : PrefixCacheAgrees prior initial (fun _ => none))
    (readback : Readback p d t ports choose pre wallet prior) :
    let P := MultiUser.run keys (play c p S T U V Pub) (fun _ => [])
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[
      completedButUnexplained (c).spec (c).I (c).v (c).schema (c).encode p (c).valid S T U V (c).check z] ≤
      reductions c p S T U V keys initial +
      ((Pr{let z ← both c p S T U V keys initial prior}[z.2.1 = true] +
        Pr{let z ← both c p S T U V keys initial prior}[z.2.2 = true]) +
        Pr{let hit ← selected c p S T U V keys initial}[hit = true]) := by
  intro P
  let ev := fun (e : Option Ev) => completedButUnexplained (c).spec (c).I (c).v (c).schema (c).encode p
    (c).valid S T U V (c).check (e,fun _ : Fin honest => [])
  have h := (report_keyed c p S T U V keys initial prior).prEvent_eq (unexpl c p S T U V)
  rw [prEvent_map,prEvent_map] at h
  have keep : Pr{let z ← keyed c p S T U V keys initial}[
      unexpl c p S T U V (augment c prior z)] =
    Pr{let z ← keyed c p S T U V keys initial}[unexpl c p S T U V z] := by
    exact congrArg (fun event => Pr{let z ← keyed c p S T U V keys initial}[event z])
      (funext fun q => propext (augment_keeps c p S T U V prior q).1)
  have pick : Pr{let z ← keyed c p S T U V keys initial}[unexpl c p S T U V z] =
      Pr{let e ← Option.map Prod.snd <$> keyed c p S T U V keys initial}[ev e] := by
    rw [prEvent_map]
    rfl
  rw [keep,pick,keyed_project,prEvent_map] at h
  refine le_trans (le_of_eq h.symm) ?_
  refine le_trans ?_ (report_cost c p S T U V keys initial prior)
  exact prEvent_mono_of_support _ _ _
    (report_cover p S T U V keys initial d t ports choose pre wallet fit prior ok readback)
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
