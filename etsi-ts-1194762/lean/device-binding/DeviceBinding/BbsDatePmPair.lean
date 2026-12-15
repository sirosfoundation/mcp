-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePair

/-! # Three compact scalar slots with a common two-plugin namespace

Left summands are BBS payloads. Right summands contain the local
plugin number and its exact native payload. Every word has the same
field interpretation. No claim about the deployed hash table. -/

namespace DeviceBinding.BbsDatePm
open Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
variable {Out : Type} (ports : Fin 3 → ScalarVerifierPort Out) (ok : Out → Bool)

abbrev Addresses := ByteArray ⊕ (Fin 2 × ByteArray)
abbrev Decorated (Out : Type) := Out × (Fin 3 → FieldWord)
abbrev ScalarStatements (i : Fin 3) := (ports i).Stmt
abbrev ScalarProofs (i : Fin 3) := (ports i).Proof × FieldWord
abbrev ScalarFirsts (i : Fin 3) := (ports i).Commit

def tag : Fin 3 → ByteArray → Addresses :=
  Fin.cases Sum.inl (fun j v => Sum.inr (j,v))

theorem tag_inj (i : Fin 3) : Function.Injective (tag i) := by
  intro x y he
  cases i using Fin.cases with
  | zero => exact Sum.inl.inj he
  | succ j => exact congrArg Prod.snd (Sum.inr.inj he)

def index : Addresses → Fin 3 := Sum.elim (fun _ => 0) (fun v => v.1.succ)

theorem index_tag (i : Fin 3) (v : ByteArray) : index (tag i v) = i := by
  fin_cases i <;> rfl

noncomputable def setting : StarSetting 3 (ScalarStatements ports) (ScalarProofs ports)
    (ScalarFirsts ports) Addresses FieldWord (Decorated Out) where
  fs i := compactScalarWordFS (ports i).fs
  stmt i o := (ports i).statement o.1
  proof i o := ((ports i).proof o.1,o.2 i)
  hashIn i s c := tag i ((ports i).payload s c)
  hashIn_inj i s c s' c' h := (ports i).payload_inj s c s' c' (tag_inj i h)
  ok := ok ∘ Prod.fst

theorem mult : HashMult (setting ports ok) 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨u,hj⟩
  have he := congrArg index (hi.trans hj.symm)
  exact (index_tag i _).symm.trans (he.trans (index_tag j _))

abbrev ell := BbsDate.ell
theorem slot_bound : (slot1 bbsScalarView ell).Bound := BbsDate.slot_bound

variable {BlsG1 : Type} [AddCommGroup BlsG1] [Module BLSScalar BlsG1]
  {L : Nat} {I : Issuer BLSScalar BlsG1 L}
  (pg : PedGens BlsG1) (core : ScalarCorePort (ports 0) I pg)
  (plugins : (i : Fin 2) → ScalarPluginPort (ports i.succ) pg)

noncomputable def socket : PairSocket BLSScalar BlsG1 L 2 (setting ports ok) I where
  sg := core.sg
  pg := pg
  slot _ := slot1 bbsScalarView ell
  coreC := core.commitments
  cidx := core.committedIndexes
  discl := core.disclosed
  dom := core.domain
  pkOf := core.pk
  coreExt s a b := core.extract s a.1 b.1
  meaning i := (plugins i).meaning
  ext i s a b := (plugins i).extract s a.1 b.1
  wire i o := (plugins i).wire o.1

local notation "X" => socket ports ok pg core plugins

theorem coreSound : (X).CoreSound := by
  intro k s a b hpk hpair
  exact core.sound k s a.1 b.1 hpk (compactScalarWordFS_transcriptPair (ports 0).fs s a b hpair)

theorem plugSound : (X).PlugSound := by
  intro i s a b hpair
  exact (plugins i).sound s a.1 b.1
    (compactScalarWordFS_transcriptPair (ports i.succ).fs s a b hpair)

theorem wired
    (hw : ∀ o, ok o = true → ∀ i,
      (∀ b ∈ (plugins i).wire o, b < (core.commitments ((ports 0).statement o)).length) ∧
        (plugins i).meaning.commits ((ports i.succ).statement o) =
          ((plugins i).wire o).map (fun b => (core.commitments ((ports 0).statement o)).getD b 0)) :
    (X).Wired := by
  intro z hz i
  exact hw z.1 hz i

end DeviceBinding.BbsDatePm
