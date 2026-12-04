-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryTransferSigned
import DeviceBinding.AuxiliaryTransferAnchor
import DeviceBinding.AuxiliaryXmdRouting
import DeviceBinding.SharedShaReplayTarget

/-! A single public byte table with three independent coordinates: the
registered transfer words, link first blocks and PA first blocks. All
three projections below are pointwise equalities for every byte query. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd AuxiliaryTransfer AuxiliaryXmd

private theorem fieldTag (i : Fin 3) : deviceFieldDST i ∈ publicXmdTags := by fin_cases i <;> decide

private theorem link_pa_disjoint (k : ByteArray) (d e : BindingDigest)
    (link : readFirst (deviceFieldDST 1) k = some d) (pa : readFirst (deviceFieldDST 2) k = some e) : False := by
  have eq := ((readFirst_spec _ k d).mp link).symm.trans ((readFirst_spec _ k e).mp pa)
  have size := congrArg ByteArray.size eq
  simp only [blockKey_size] at size
  exact (by decide : (deviceFieldDST 1).size ≠ (deviceFieldDST 2).size) (Nat.add_left_cancel size)

private theorem transfer_xmd_disjoint {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (i : Fin 3) (k : ByteArray) (d e : BindingDigest) (j : Fin limbs) (t : Fin reps)
    (tr : readTransfer limbs reps k = some (d,j,t)) (block : readFirst (deviceFieldDST i) k = some e) : False :=
  transfer_not_xmd_block d j t e.val 1 _ (fieldTag i)
    (((readTransfer_spec fits k d j t).mp tr).symm.trans ((readFirst_spec _ k e).mp block))

theorem commute_transfer {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (i : Fin 3)
    (outside : ByteArray → BindingDigest) (b : Blocks limbs reps) (w : SeedTable) :
    joined (joinFirst outside (deviceFieldDST i) w) b = joinFirst (joined outside b) (deviceFieldDST i) w := by
  funext k
  cases tr : readTransfer limbs reps k with
  | none => simp [joined,joinFirst,tr]
  | some site =>
    obtain ⟨d,j,t⟩ := site
    cases block : readFirst (deviceFieldDST i) k with
    | none => simp [joined,joinFirst,tr,block]
    | some e => exact (transfer_xmd_disjoint fits i k d e j t tr block).elim

theorem commute_link_pa (outside : ByteArray → BindingDigest) (link pa : SeedTable) :
    joinFirst (joinFirst outside (deviceFieldDST 1) link) (deviceFieldDST 2) pa =
      joinFirst (joinFirst outside (deviceFieldDST 2) pa) (deviceFieldDST 1) link := by
  funext k
  cases a : readFirst (deviceFieldDST 1) k with
  | none => simp [joinFirst,a]
  | some d =>
    cases b : readFirst (deviceFieldDST 2) k with
    | none => simp [joinFirst,a,b]
    | some e => exact (link_pa_disjoint k d e a b).elim

abbrev World (limbs reps : Nat) := Blocks limbs reps × SeedTable × SeedTable

def sha {limbs reps : Nat} (outside : ByteArray → BindingDigest) (world : World limbs reps) :=
  joined (joinFirst (joinFirst outside (deviceFieldDST 1) world.2.1) (deviceFieldDST 2) world.2.2) world.1

theorem at_link {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (world : World limbs reps) :
    sha outside world =
      joinFirst (joined (joinFirst outside (deviceFieldDST 2) world.2.2) world.1) (deviceFieldDST 1) world.2.1 := by
  unfold sha
  rw [commute_link_pa, commute_transfer fits]

theorem at_pa {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (world : World limbs reps) :
    sha outside world =
      joinFirst (joined (joinFirst outside (deviceFieldDST 1) world.2.1) world.1) (deviceFieldDST 2) world.2.2 :=
  commute_transfer fits 2 _ _ _

open OracleSpec OracleComp ShakeFork Rewinding

noncomputable def signedOutputs {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog) :
    ProbComp (World limbs reps → A × SigningLog) :=
  fixedTape.eagerTable fun world => simulateQ (Signing.Table.fixed (sha outside world))
    (lowerRaw (compileMarked secret shake P log))

/-- The same deterministic raw query program realizes the actual wallet and
randomized signer on every transfer, link and PA table. This fixes private
randomness once, before choosing domains or auxiliary replies. -/
theorem one_private_tape {limbs reps q : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) (F : World limbs reps → A × SigningLog)
    (supported : F ∈ support (signedOutputs outside secret shake P log)) :
    ∃ client : OracleComp RawSHA (A × SigningLog), IsQueryBoundP client (fun _ => True) q ∧
      ∀ world, AuxiliaryTransfer.run client (sha outside world) = F world := by
  let program := lowerRaw (compileMarked secret shake P log)
  obtain ⟨tape,law⟩ := eagerTable_fixedEnvironment
    (fun world => simulateQ (Signing.Table.fixed (sha outside world)) program) F supported
  let state : TapeState := (tape, fixedTape.begin)
  exact ⟨onTape program state, onTape_budget program state q (compileRaw_sha_budget _ _ _ _ q budget),
    fun world => (onTape_exact program _ state).trans (law world)⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
