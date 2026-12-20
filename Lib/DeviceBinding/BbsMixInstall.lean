-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixPrice

/-! Exhibit the exact installed BBS client as a function of public configurations and digest, with no pending witness or private issuer parameter. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


structure Installation where
  config : Nonce → BbsDatePm.Config 6 2 2 BLSScalar
  order : ∀ i, (config i).indexes = DatePm.Ordered.slots
  cyclic : ∀ i, Function.Bijective (fun z : BLSScalar => z • (config i).pg.Y1)
  digest : ByteArray → BindingDigest

open DatePm.Ordered (shown slots stripped)
namespace Installation
variable (I : Installation) (i : Nonce)
local notation "C" => I.config i
local notation "V" => I.config (DateComparison.Six.nonce 0)
def indices : IndexPlan ((C).toConfig.request i.val) shown 5 where
  hidden := Fin.succ
  enumeration := by decide
  committedPos := Fin.castLE (by decide)
  committed := by
    change ∀ j, (C).indexes j = _
    rw [I.order]
    intro j; fin_cases j <;> rfl
  ordered := by
    change (List.ofFn fun b => ((C).indexes b).val).Pairwise (· < ·)
    rw [I.order]; decide
  bound := by decide
  count := by decide

def guardShape : PSDatePm.Config 6 2 1 2 BLSScalar where
  pg := (V).pg
  base := (V).setup.bp2
  context := []
  pos := (V).indexes
  unique := (V).unique
  rev := fun _ => 0
  distinct := by decide
  disjoint := by
    rw [I.order]
    change [(0 : Fin 6)].Disjoint [1,2]
    simp
  date := (V).date
  encode := (V).encode
  admits := (V).admits
  pm := (V).pm
  uniqueSeeds := (V).uniqueSeeds
  seedRule := (V).seedRule

def eligible (m : Record) :=
  I.guardShape.Ready m ∧ Bm (V).setup.generators (V).issuer.domain m ≠ 0
def packet (m : Record) (j : Nonce) : Published :=
  let c := I.config j
  let v : HolderInputs 6 2 :=
    ⟨⟨stripped (m 0),slots,0⟩,shown,c.issuer.domain,c.setup.bp2,c.issuer.point⟩
  let name := (m 2 + m 1 * c.pm.scopeScalar) • c.pm.scopePoint
  let init : c.toConfig.Single 5 :=
    ⟨⟨j.val,by rw [j.property]; decide⟩,0,[(0,m 0)],v.disclosed,
      v.statement (c.toConfig.request j.val) (I.indices j),I.cyclic j⟩
  ⟨c,init,fun _ ctx nonce points =>
    I.digest (bytes (framePresentationHeader nonce.val ctx ++ frameUint 32 (m 0).val ++
      frameBlsCorePointWords (fun _ : Fin 1 => name) ++ frameBlsCorePointWords points)),name⟩

noncomputable def program {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (A : UnfAdv Addr FieldWord BLSScalar BlsG1 BLSScalar Challenge Submitted
      (ConfiguredBbsPublicKey (V).setup) 6)
    {n : ℕ} (a : Schedule I.eligible n A.St) (q : ℕ) :=
  reporter e (V) A I.eligible a I.packet q
end Installation

noncomputable def data (p : Parameters) : Installation :=
  ⟨left p,fun _ => rfl,fun _ => p.cyclic,p.digest⟩

theorem public_data (p : Parameters) :
    (data p).eligible = good p ∧ (data p).packet = front p := ⟨rfl,rfl⟩

end DeviceBinding.BbsShows.Mixed
