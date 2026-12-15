-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.CanonicalFourSocket
import Socket.Credential.BbsGame

/-! # A two-entry logical game on the existing compact scalar verifiers

One tagged scalar word at each address. No EPH or pseudonym verifier
is installed, and no assertion about independent setup is needed.
The accepted proof supplies the two queried scalar words explicitly.
-/

namespace DeviceBinding.BbsDate
open Star Socket

set_option exponentiation.threshold 1024
variable {Out : Type} (ports : Fin 2 → ScalarVerifierPort Out) (ok : Out → Bool)

abbrev Addresses := Fin 2 × ByteArray
abbrev Decorated (Out : Type) := Out × (Fin 2 → FieldWord)
abbrev ScalarStatements (i : Fin 2) := (ports i).Stmt
abbrev ScalarProofs (i : Fin 2) := (ports i).Proof × FieldWord
abbrev ScalarFirsts (i : Fin 2) := (ports i).Commit

noncomputable def setting : StarSetting 2 (ScalarStatements ports) (ScalarProofs ports)
    (ScalarFirsts ports) Addresses FieldWord (Decorated Out) where
  fs i := compactScalarWordFS (ports i).fs
  stmt i o := (ports i).statement o.1
  proof i o := ((ports i).proof o.1,o.2 i)
  hashIn i s c := (i,(ports i).payload s c)
  hashIn_inj i s c s' c' h := (ports i).payload_inj s c s' c' (congrArg Prod.snd h)
  ok := ok ∘ Prod.fst

theorem mult : HashMult (setting ports ok) 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨u,hj⟩
  exact congrArg Prod.fst (hi.trans hj.symm)

abbrev ell := wordModulusFibreCeiling bbsScalarOrder

theorem slot_bound : (slot1 bbsScalarView ell).Bound := by
  intro c
  constructor
  · simp [slot1]
  · change (Finset.univ.filter fun w : FieldWord =>
      decide (bbsScalarView c ≠ bbsScalarView w) = false).card ≤ _
    simp only [decide_eq_false_iff_not,not_not]
    change (Finset.univ.filter fun w : FieldWord =>
      c.val % bbsScalarOrder = w.val % bbsScalarOrder).card ≤ wordModulusFibreCeiling bbsScalarOrder
    simpa only [eq_comm] using wordModulo_fibre_le bbsScalarOrder c

variable {BlsG1 : Type} [AddCommGroup BlsG1] [Module BLSScalar BlsG1]
  {L : Nat} {I : Issuer BLSScalar BlsG1 L}
  (pg : PedGens BlsG1) (core : ScalarCorePort (ports 0) I pg)
  (date : ScalarPluginPort (ports 1) pg)

noncomputable def socket : PairSocket BLSScalar BlsG1 L 1 (setting ports ok) I where
  sg := core.sg
  pg := pg
  slot _ := slot1 bbsScalarView ell
  coreC := core.commitments
  cidx := core.committedIndexes
  discl := core.disclosed
  dom := core.domain
  pkOf := core.pk
  coreExt s a b := core.extract s a.1 b.1
  meaning := by
    refine Fin.cases ?_ (fun j => Fin.elim0 j)
    exact date.meaning
  ext := by
    refine Fin.cases ?_ (fun j => Fin.elim0 j)
    exact fun s a b => date.extract s a.1 b.1
  wire _ o := date.wire o.1

local notation "X" => socket ports ok pg core date

theorem coreSound : (X).CoreSound := by
  intro k s a b hpk hpair
  exact core.sound k s a.1 b.1 hpk (compactScalarWordFS_transcriptPair (ports 0).fs s a b hpair)

theorem plugSound : (X).PlugSound := by
  intro i s a b hpair
  fin_cases i
  exact date.sound s a.1 b.1 (compactScalarWordFS_transcriptPair (ports 1).fs s a b hpair)

theorem wired
    (hw : ∀ o, ok o = true →
      (∀ b ∈ date.wire o, b < (core.commitments ((ports 0).statement o)).length) ∧
        date.meaning.commits ((ports 1).statement o) =
          (date.wire o).map (fun b => (core.commitments ((ports 0).statement o)).getD b 0)) :
    (X).Wired := by
  intro z hz i
  fin_cases i
  exact hw z.1 hz

end DeviceBinding.BbsDate
