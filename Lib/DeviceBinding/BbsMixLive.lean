-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixFlag
import Socket.Credential.MultiLive

/-! The only input used by the comparison in addition to the public recipe is a valid auxiliary pair. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)

noncomputable def world (pair : Sample) (valid : pair.Valid p.x) : Port.World (interface (good p)) :=
  model (sign p) (fun m r => attempt e p m (r.getD (0,0)).1 (r.getD (0,0)).2)
    (fun m i => simulate e (front p m i) pair) 3 blsOrder
    (fun m hm r hr ne => growth e p m _ _ (issued p m hm.2 r hr ne))
    (fun m hm r hr ne i t n ht => single e p m _ _ i t pair (issued p m hm.2 r hr ne i) valid n ht)

structure Schedule (ok : Record → Prop) (n : ℕ) (S : Type) where
  steps : List ((interface ok).Step n S)
  first : S
  cap : Port.Caps

variable {n : ℕ} {S : Type}
def game (ok : Record → Prop) (a : Schedule ok n S) : Port.Game (interface ok) n S :=
  ⟨a.steps,a.first,fun _ => none,a.cap⟩
noncomputable def plan (ok : Record → Prop) (a : Schedule ok n S) :=
  Port.compile a.steps (Port.start (interface ok) n a.first (fun _ => none) a.cap)
noncomputable def execute (a : Schedule (good p) n S) :=
  Tree.play (sign p) (showAt e p) Tree.snapshot (plan (good p) a) (fun _ => none) []
noncomputable def before (a : Schedule (good p) n S) :=
  Tree.charge (sign p) (showAt e p) (fun _ q => (occupied q.2 : ℝ≥0∞) / blsOrder)
    (plan (good p) a) (fun _ => none)

end DeviceBinding.BbsShows.Mixed
