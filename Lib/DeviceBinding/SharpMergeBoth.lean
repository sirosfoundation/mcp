-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergePrefix
import DeviceBinding.SharpMergeLast

/-! Reconstruct only the keys actually read. Keep the three earlier writes when the last step returns no proof. A failed prefix has no final query. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)

local notation "Z" => Show.Record L N D k
def combine (f : Front L N D) (y : Honest.Result L N D) (z : Last.Result k) : Z :=
  ((f,y), if y.1.isSome then z else (none,τ))

noncomputable def restore (name : BlsG1) (z : Z) : Z :=
  combine τ z.1.1 (firstThree p i hash σ z.1.2)
    (last pm p.bases.pg (nativeAt i pm name z.1.1) τ z.2)

local notation "U" => (fun _ : ByteArray => (none : Option FieldWord))

theorem restore_combine (name : BlsG1) (f : Front L N D)
    (y : Honest.Result L N D) (z : Last.Result k) :
    restore p i hash pm σ τ name (combine U f y z) =
      combine τ f (firstThree p i hash σ y)
        (last pm p.bases.pg (nativeAt i pm name f) τ z) := by
  rcases y with ⟨_|o,t⟩ <;> rfl

theorem lateStop (f : Front L N D) (o : Packet L N D) (t : Honest.Table L N D)
    (name : BlsG1) (free : ∀ j, σ (readQueries p i hash o j) = none) :
    restore p i hash pm σ τ name ((f,some o,t),none,U) =
    ((f,some o,applyThree σ (readQueries p i hash o) (t (readQueries p i hash o 0))
      (t (readQueries p i hash o 1)) (t (readQueries p i hash o 2))),none,τ) := by
  simp only [restore,combine,firstThree,priorThree,free,Option.isSome_none,
    Bool.false_or,Bool.false_eq_true,ite_false,last]
  rfl

end DeviceBinding.SharpVec.WithPm.OnePass
