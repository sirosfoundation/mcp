-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplaySetting

/-! The public checks followed by the original keyed gate give exactly
the wallet decision at all three retained words. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem scalar_eq (u : BLSScalar) (w : FieldWord) :
    u.val = bbsScalarView w ↔ u = scalarAnswer w := by
  rw [← scalarAnswer_val]
  exact ⟨fun h => ZMod.val_injective _ h,congrArg ZMod.val⟩

theorem holder_accepts (f : Front) (a : HolderProof BLSScalar) (w : FieldWord) :
    (compactScalarWordFS holderFS).accepts f (a,w) w =
      (holderCompact f.statement).accepts f.statement a (scalarAnswer w) := by
  rw [compactScalarWordFS_accepts]
  simp only [CompactFS.accepts,holderFS,holderCompact,scalar_eq]
  rfl

theorem validity_accepts (f : Front) (a : Proof BLSScalar) (w : FieldWord) :
    (compactScalarWordFS validityFS).accepts f (a,w) w =
      (compact f.statement).accepts f.statement a (scalarAnswer w) := by
  rw [compactScalarWordFS_accepts]
  simp only [CompactFS.accepts,validityFS,compact,scalar_eq]
  rfl

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
local notation "V" => setting p d n hash

theorem challenged (z : Decor) (i : Fin 3) :
    ((V).fs i).chal ((V).stmt i z) ((V).proof i z) = z.2 i := by
  fin_cases i <;> rfl

theorem reads (z : Decor) (a : Words) (h : (V).accepts z a = true) :
    z.2 = a := by
  funext i
  have E := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i)
  exact (challenged p d n hash z i).symm.trans (of_decide_eq_true (Bool.and_eq_true_iff.mp E).2)

theorem decision (x : BLSScalar) (z : Decor) :
    Accepted p d n hash x z ↔
      (V).accepts z z.2 = true ∧ keyedCheck p x z.1.points = true := by
  let f := front p d n hash z.1.points
  let check (i : Fin 3) := ((V).fs i).accepts ((V).stmt i z) ((V).proof i z) (z.2 i)
  have h : check 0 =
      (holderCompact f.statement).accepts f.statement z.1.holder (scalarAnswer (z.2 0)) :=
    holder_accepts f z.1.holder (z.2 0)
  have v : check 1 =
      (compact f.statement).accepts f.statement z.1.validity (scalarAnswer (z.2 1)) :=
    validity_accepts f z.1.validity (z.2 1)
  have t : check 2 = (d.fs p.pg).accepts f.dateView z.1.date (bbsScalarView (z.2 2)) :=
    compactScalarWordFS_accepts (d.fs p.pg) f.dateView z.1.date (z.2 2)
  change ((((keyedCheck p x z.1.points && (V).ok z) &&
    (holderCompact f.statement).accepts f.statement z.1.holder (scalarAnswer (z.2 0))) &&
    (compact f.statement).accepts f.statement z.1.validity (scalarAnswer (z.2 1))) &&
    (d.fs p.pg).accepts f.dateView z.1.date (bbsScalarView (z.2 2))) = true ↔ _
  rw [← h, ← v, ← t]
  simp only [StarSetting.accepts, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨K,O⟩,A⟩,B⟩,C⟩
    refine ⟨⟨O,?_⟩,K⟩
    intro i _
    fin_cases i
    · exact A
    · exact B
    · exact C
  · rintro ⟨⟨O,A⟩,K⟩
    exact ⟨⟨⟨⟨K,O⟩,A 0 (List.mem_finRange _)⟩,A 1 (List.mem_finRange _)⟩,A 2 (List.mem_finRange _)⟩

end DeviceBinding.SharpDate.Replay
