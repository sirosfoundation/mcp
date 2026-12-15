-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMasks
import DeviceBinding.PSFourOwnRun
import Socket.Proofs.Unforge.Main

/-! # The whole mask and device sampler on a fresh logical cache

Check the PM mask before attempting the signature or any transfer.
All signature and transfer failures remain in the distribution. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open G1 G2 FourWalletRetry SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

abbrev Reply (m : ℕ) := MixedChallenge .sharedBit m cfg.reps cfg.bc

abbrev Attempt := Output BlsG1 TomPoint Key cfg (C).stmt.commitments.length
  (Reply (C).stmt.commitments.length)

abbrev Draw := Σ t : (scalar p).Tape, Attempt p d n t.two.opening

noncomputable def device : ProbComp (Attempt p d n r) :=
  realMixed registeredDevicePointEncoding C W (fun _ => none)

def Finished (v : Draw p d n) : Prop :=
  Sent p d n v.1.two.opening v.2

noncomputable def tryDevice (t : (scalar p).Tape) : ProbComp (Draw p d n) :=
  Sigma.mk t <$> device p d n t.two.opening

noncomputable def gated (t : (scalar p).Tape) : ProbComp (Option (Draw p d n)) :=
  if (scalar p).keep t.mask then some <$> tryDevice p d n t else pure none

def Released (o : Option (Draw p d n)) : Prop :=
  ∃ v, o = some v ∧ (scalar p).keep v.1.mask = true ∧ Finished p d n v

theorem point (t : (scalar p).Tape) :
    Pr{let z ← gated p d n t}[¬ Released p d n z] ≤
      Pr{let z ← (pure t : ProbComp (scalar p).Tape)}[(scalar p).keep z.mask ≠ true] +
      Pr{let z ← tryDevice p d n t}[¬ Finished p d n z] := by
  by_cases keep : (scalar p).keep t.mask = true
  · apply le_add_left
    unfold gated
    rw [ite_eq_left keep]
    simp only [tryDevice,prEvent_map,Released]
    simp [keep]
  · apply le_add_right
    simp [gated,keep,Released]

variable (direct : Bool)
noncomputable def run := tapes p direct >>= gated p d n
noncomputable def loss := maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹

theorem missing_le (salt : SaltBound p n) :
    Pr{let o ← run p d n direct}[¬ Released p d n o] ≤ loss direct := by
  refine (prEvent_bind_le_add_of_forall_le (tapes p direct) (gated p d n)
    pure (tryDevice p d n) (fun o => ¬ Released p d n o)
    (fun t => (scalar p).keep t.mask ≠ true) (fun z => ¬ Finished p d n z)
    (point p d n)).trans ?_
  rw [bind_pure]
  refine add_le_add (mask_budget p direct) ?_
  apply Socket.prEvent_bind_le_of_support
  intro t _
  unfold tryDevice
  erw [prEvent_map]
  exact no_release p d n t.two.opening (fun _ => none) salt

end DeviceBinding.PSFour.Typed.Six
