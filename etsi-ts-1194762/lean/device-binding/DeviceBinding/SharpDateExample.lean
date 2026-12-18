-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateLaunch
import DeviceBinding.SharpDateSwap

/-! Three presentations using the same signed position, hidden value,
opening and DATE code. The logical digest function is free to distinguish
all issuer contexts. Equality of DATE outputs is tested separately at
a common digest. The BBS core word is one in this deterministic example. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Fixture

inductive Context
  | bbsKey (issuer : BlsG2) (domain : BLSScalar) (ctx : Octets) (pg : PedGens BlsG1)
  | psKey (issuer : Socket.Credential.PS.Public BlsG2 1) (ctx : Octets) (pg : PedGens BlsG1)
  | sharpKey (params : Parameters)

abbrev Recipe := Context → Request → PluginNonce → BlsG1 → BindingDigest

variable (b : Basis) (h : Recipe) (tape : Tape request)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (P : PSDate.Address GT 1 1 0 → FieldWord)
  (S : Address → FieldWord)

def bContext : Context :=
  .bbsKey (bbs b).issuer.point (bbs b).issuer.domain (bbs b).context (bbs b).pg

def pContext : Context := .psKey (psHolder b).key (ps b).context (ps b).pg

def bRoot := h (bContext b) request nonce (common b)
def pRoot := h (pContext b) request nonce (common b)
def sHash : Digest := fun params => h (.sharpKey params)

/-- Hold the DATE function fixed while leaving all PS core replies free. -/
def psOracle : PSDate.Address GT 1 1 0 → FieldWord
  | .inl core => P (.inl core)
  | .inr key => S (.date key)

local notation "B" => bbsInput b (bRoot b h) tape
local notation "BO" => bbsOracle (S ∘ Address.date)
local notation "PO" => psOracle P S
local notation "BX" => bbsOutput b (bRoot b h) tape (S ∘ Address.date)
local notation "PX" => PSDate.Config.wallet (ps b) (psHolder b) nonce (pRoot b h)
  (psTape b tape) e (Basis.cyclic b) PO
local notation "SX" => wallet (sharp b) request nonce (sHash h) S (Basis.cyclic b)
  (tag b) draws 1 tape
local notation "BD" => bbsDriver B BO
local notation "PD" => psDriver e (ps b) (psHolder b) nonce (pRoot b h)
  (psTape b tape) (Basis.cyclic b) PO
local notation "SD" => sharpDriver (sharp b) request nonce (sHash h) S (Basis.cyclic b)
  (tag b) draws 1 tape
local notation "BF" => BbsDate.setting (BbsDate.Config.ports (bbs b) e) (BbsDate.Config.check (bbs b))
local notation "PF" => PSDate.Config.setting (ps b) e

/-- All three calls actually return. No BBS success premise. -/
theorem launch :
    (BD).run (S ∘ Address.date) = some BX ∧
    (PD).run (S ∘ Address.date) = PX ∧
    (SD).run (S ∘ Address.date) = SX :=
  ⟨(bbs_run B BO).trans (bbs_success b (bRoot b h) tape (S ∘ Address.date)),
   ps_run e (ps b) (psHolder b) nonce (pRoot b h) (psTape b tape) b.cyclic PO,
   sharp_run (sharp b) request nonce (sHash h) S b.cyclic (tag b) draws 1 tape⟩

/-- Recompute each digest with its own key and the actual packet commitment.
Both reference verifiers read the answers back at the reconstructed keys. -/
theorem all_accept [DecidableEq GT] :
    let bo := BX
    let po := PX
    let so := SX
    bo.1.digest = h (bContext b) request nonce (bo.1.statement.fields.commitments 0) ∧
    po.1.digest = h (pContext b) request nonce (po.1.commitments 0) ∧
    (BF).accepts bo (fun i => BO ((BF).hashOf i bo)) = true ∧
    (PF).accepts po (fun i => PO ((PF).hashOf i po)) = true ∧
    verify (sharp b) request nonce (sHash h) S 1 so = true := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact (B).complete e BO BX (bbs_success b (bRoot b h) tape (S ∘ Address.date))
  · exact (ps b).complete (psHolder b) nonce (pRoot b h) (psTape b tape) e b.cyclic (psReady b e) PO
  · exact complete (sharp b) request nonce (sHash h) S b.cyclic (tag b) draws 1 tape 1 (ready b)

/-- Equality of inputs is derived at a common digest. Neither receipt,
range proof, payload nor verifier behaviour is taken as an assumption. -/
theorem identical_date
    (commonB : bRoot b h = h (.sharpKey (sharp b)) request nonce (common b))
    (commonP : pRoot b h = h (.sharpKey (sharp b)) request nonce (common b)) :
    let bo := BX
    let po := PX
    let so := SX
    let shared := observe request (gens b) (front (sharp b) request nonce (sHash h) so.points).dateView so.date
    observe request (gens b) ((bbs b).dateView bo.1) bo.1.dateProof = shared ∧
    observe request (gens b) ((ps b).dateView po.1) po.1.dateProof = shared := by
  have beq : (BD).call = (SD).call := by rw [commonB]; rfl
  have peq : (PD).call = (SD).call := by rw [commonP]; rfl
  constructor
  · exact swap_bbs B BO nonce (sharp b) request (sHash h) S b.cyclic (tag b) draws 1 tape
      beq (by rw [beq]; rfl) BX (bbs_success b (bRoot b h) tape (S ∘ Address.date))
  · exact swap_ps e (ps b) (psHolder b) nonce (pRoot b h) (psTape b tape) b.cyclic PO
      (sharp b) request (sHash h) S b.cyclic (tag b) draws 1 tape peq (by rw [peq]; rfl)

end Fixture
end DeviceBinding.SharpDate
