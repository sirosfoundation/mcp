-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixRow
import Socket.Credential.MultiMixture
import Socket.Credential.MultiSharedPort

/-! Public admission and refusal with a separately generated private holder key. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)

abbrev allowed (m : Item L Raw) :=
  Admissible p pol m.2.2 m.2.1 m.1 ∧ Extra p pm (pol.encode ∘ m.2.2)

abbrev channel [DecidableEq (Address L N D)] := MultiUser.shared (Hash L N D) FieldWord PluginNonce (Out L N D k)
  Signature (fun _ => True) (allowed p pm pol)

noncomputable def coin (m : Item L Raw) (d : BLSScalar) := reply p x pol (m.2,d)
noncomputable def sign (m : Item L Raw) := coin p x pol m <$> ($ᵗ BLSScalar)
noncomputable def refuse (_ : Item L Raw) :=
  (fun d => decide (d = 0)) <$> ($ᵗ BLSScalar)
noncomputable def grant := MultiUser.accepted (refuse (L:=L) (Raw:=Raw))

variable (setup : Setup p x)
include setup in
theorem flag (m : Item L Raw) (hm : allowed p pm pol m) :
    ((fun d => (coin p x pol m d).isNone) <$> ($ᵗ BLSScalar)) =ᵈ refuse m := by
  have E := Exposure.publicRefusal p x pol m.2.2 m.2.1 m.1 setup hm.1
  have h : (fun d => (coin p x pol m d).isNone) =
      fun d => (Honest.issue p x pol m.2.2 m.2.1 d).isNone := by
    funext d
    change (Option.map Entry.reply (entry p x pol (m.2,d))).isNone = (entry p x pol (m.2,d)).isNone
    cases entry p x pol (m.2,d) <;> rfl
  rw [h]; exact E

noncomputable local instance : Inhabited (BlsG1 × BLSScalar) := ⟨(0,0)⟩

include setup in
theorem splitLaw (m : Item L Raw) (h : True ∧ allowed p pm pol m) :
    sign p x pol m =ᵈ Tree.mixture (fun z => pending (coin p x pol z)) grant m :=
  mixture_law (coin p x pol) grant m ((flag p pm x pol setup m h.2).trans (flagLaw refuse m))

theorem refusal (m : Item L Raw) (_h : True ∧ allowed p pm pol m) :
    Pr{let b ← grant m}[b = false] ≤ 1 / (blsOrder : ℝ≥0∞) := by
  rw [grant,rejected,refuse,prEvent_map]
  simp only [decide_eq_true_eq]
  rw [SampleableType.prEvent_uniformSample_eq_singleton,ZMod.card,one_div]

end DeviceBinding.SharpVec.WithPm.Mixed
