-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourSlot
import Mathlib.Data.List.GetD

/-! # The mixed socket with the canonical device slot and EV-3 positions

The core CD-10 and date/pseudonym extraction ports state their representation
and soundness obligations over the native compact transcript pair. Their
wiring premises match the ordered commitments returned by their certified
ACL2 readers. The device port uses the existing proved extractor. Its wire
positions are the validated fixed request's EV-3 positions, and its decoded
core vector must be the one read by the core verifier. -/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

structure ScalarCorePort {G1 Out : Type} [AddCommGroup G1] [Module BLSScalar G1] {L : Nat}
    (port : ScalarVerifierPort Out) (I : Issuer BLSScalar G1 L) (pg : PedGens G1) where
  sg : SigGens G1 L
  commitments : port.Stmt → List G1
  committedIndexes : port.Stmt → List (Fin L)
  disclosed : port.Stmt → List (Fin L × BLSScalar)
  domain : port.Stmt → BLSScalar
  pk : port.Stmt → I.PK
  extract : port.Stmt → port.Proof → port.Proof → CoreResult BLSScalar G1 L
  sound : ∀ k s a b, pk s = I.pk k → port.fs.TranscriptPair s a b →
    coreHolds sg pg (I.sk k) domain commitments committedIndexes disclosed s (extract s a b)

structure ScalarPluginPort {G1 Out : Type} [AddCommGroup G1] [Module BLSScalar G1]
    (port : ScalarVerifierPort Out) (pg : PedGens G1) where
  meaning : Meaning BLSScalar G1 port.Stmt
  extract : port.Stmt → port.Proof → port.Proof → meaning.Result
  sound : ∀ s a b, port.fs.TranscriptPair s a b → meaning.Holds pg s (extract s a b)
  wire : Out → List Nat

namespace CanonicalFourSlot

private theorem scalarWordSlot_bound :
    (slot1 bbsScalarView (wordModulusFibreCeiling bbsScalarOrder)).Bound := by
  intro c
  constructor
  · simp [slot1]
  · change (Finset.univ.filter fun w : FieldWord =>
      decide (bbsScalarView c ≠ bbsScalarView w) = false).card ≤ _
    simp only [decide_eq_false_iff_not, not_not]
    change (Finset.univ.filter fun w : FieldWord =>
      c.val % bbsScalarOrder = w.val % bbsScalarOrder).card ≤ wordModulusFibreCeiling bbsScalarOrder
    simpa only [eq_comm] using wordModulo_fibre_le bbsScalarOrder c

private theorem scalarPair {Out Padding : Type} [Fintype Padding] (port : ScalarVerifierPort Out)
    (s : port.Stmt) (a b : (port.Proof × FieldWord) × Padding)
    (h : CompatPair (compactFSWithPadding (Equiv.refl _) (compactScalarWordFS port.fs))
      (paddedPairSlot (Equiv.refl _) (slot1 bbsScalarView (wordModulusFibreCeiling bbsScalarOrder))) s a b) :
    port.fs.TranscriptPair s a.1.1 b.1.1 :=
  compactScalarWordFS_transcriptPair port.fs s a.1 b.1
    (compactFSWithPadding_compatPair (Equiv.refl _) _ _ scalarWordSlot_bound s a b h)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)

/-- The order is the fixed EV-3 order, not a set of positions. -/
def deviceWire : List Nat := List.ofFn (fun j => (codec.request.corePosition j).val)

omit [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
theorem deviceWire_spec (s : codec.Stmt) (c : List G1) (bx : Nat)
    (hc : c = List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec s).coreCommitments) :
    (∀ b ∈ deviceWire codec, b < c.length) ∧
      (codec.nativeStatement s bx).val.commitments =
        (deviceWire codec).map (fun b => c.getD b 0) := by
  subst c
  constructor
  · intro b hb
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hb
    rw [List.length_ofFn]
    exact (codec.request.corePosition j).isLt
  · rw [deviceWire, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    have hb : (codec.request.corePosition j).val <
        (List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec s).coreCommitments).length := by simp
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ hb]
    simp

private noncomputable def meaningAt (i : Fin 3) : Meaning BLSScalar G1 (Stmt codec scalar i.succ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (plugins 0).meaning
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact (plugins 1).meaning
    · refine Fin.cases ?_ (fun n => nomatch n) k
      exact codec.compactMeaning order messageHash GT HT

private noncomputable def extAt (p : Fin 3) :
    Stmt codec scalar p.succ → Proof (profile := profile) codec scalar p.succ →
      Proof (profile := profile) codec scalar p.succ →
        (meaningAt codec scalar order messageHash pg GT HT plugins p).Result := by
  refine Fin.cases ?_ (fun i => ?_) p
  · exact fun s a b => (plugins 0).extract s a.1.1 b.1.1
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact fun s a b => (plugins 1).extract s a.1.1 b.1.1
    · refine Fin.cases ?_ (fun n => nomatch n) j
      exact codec.compactExt (profile := profile) order messageHash pg GT HT

/-- The canonical application supplies the fixed scalar-role verifiers, actual device extractor,
    and exact EV-3 device wire, on one common challenge type. -/
noncomputable def socket : PairSocket BLSScalar G1 L 3
    (setting (profile := profile) codec scalar device order messageHash pg GT HT ok) I where
  sg := core.sg
  pg := pg
  slot := fourSlot profile limbs cfg.reps cfg.bc
  coreC := core.commitments
  cidx := core.committedIndexes
  discl := core.disclosed
  dom := core.domain
  pkOf := core.pk
  coreExt s a b := core.extract s a.1.1 b.1.1
  meaning := meaningAt codec scalar order messageHash pg GT HT plugins
  ext := extAt (profile := profile) codec scalar order messageHash pg GT HT plugins
  wire i o := Fin.lastCases (deviceWire codec) (fun j => (plugins j).wire o.1) i

theorem socket_coreSound :
    (socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins).CoreSound := by
  intro k s a b hpk hpair
  exact core.sound k s a.1.1 b.1.1 hpk (scalarPair (scalar 0) s a b hpair)

theorem socket_plugSound :
    (socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins).PlugSound := by
  intro i s a b hpair
  fin_cases i
  · exact (plugins 0).sound s a.1.1 b.1.1 (scalarPair (scalar 1) s a b hpair)
  · exact (plugins 1).sound s a.1.1 b.1.1 (scalarPair (scalar 2) s a b hpair)
  · exact codec.compactFS_pairSound order messageHash pg GT HT s a b hpair

/-- The device wiring is derived from the core vector correspondence and fixed EV-3 positions.
    The two scalar plugin premises use their native decoded view and positions. -/
theorem socket_wired
    (coreDecoded : ∀ o, ok o = true → core.commitments ((scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement o)).coreCommitments)
    (scalarWired : ∀ o, ok o = true → ∀ i : Fin 2,
      (∀ b ∈ (plugins i).wire o, b < (core.commitments ((scalar 0).statement o)).length) ∧
        (plugins i).meaning.commits ((scalar i.succ).statement o) =
          ((plugins i).wire o).map (fun b => (core.commitments ((scalar 0).statement o)).getD b 0)) :
    (socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins).Wired := by
  intro z hz i
  fin_cases i
  · exact scalarWired z.1 hz 0
  · exact scalarWired z.1 hz 1
  · exact deviceWire_spec codec (device.statement z.1) _ cfg.bx (coreDecoded z.1 hz)

end CanonicalFourSlot

end DeviceBinding
