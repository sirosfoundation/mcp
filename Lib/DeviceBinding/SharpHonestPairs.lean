-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestReaders

/-! Apply the public identities to the original wallet answer and honest
siblings. Only the challenge of the corresponding role must differ after
scalar reduction. The two siblings may be different complete packets.
Obtaining the siblings is a separate probabilistic obligation. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)
    (a b c a' b' : FieldWord)

local notation "A" => answer p d n hash cyclic w r
local notation "O" => answer p d n hash cyclic w r a b c
local notation "S" => prepare p w r.t n r.rho

theorem answer_recovered (dh : scalarAnswer a ≠ scalarAnswer a')
    (dv : scalarAnswer b ≠ scalarAnswer b') :
    ExactRead p d n hash w r O (A a b' c).validity (A a' b c).holder :=
  exact_read p d n hash w r O _ _ rfl
    (read_response (secrets w r.t r.rho) r.t.mask _ _ dv)
    (read_holder (w.holder + r.t.shift) r.t.holderMask _ _ dh)

theorem answer_pairs (x : BLSScalar) (valid : Issued p w x)
    (dh : scalarAnswer a ≠ scalarAnswer a') (dv : scalarAnswer b ≠ scalarAnswer b') :
    (holderCompact S).TranscriptPair S (O).holder (A a' b c).holder ∧
    (compact S).TranscriptPair S (O).validity (A a b' c).validity ∧
    ExactRead p d n hash w r O (A a b' c).validity (A a' b c).holder := by
  obtain ⟨nzA,nzD,_⟩ := keyed p w r.t n r.rho x valid
  refine ⟨?_,honest_pair S (secrets w r.t r.rho) r.t.mask _ _
    (represents_honest p w r.t n r.rho) ⟨nzA,nzD⟩ dv,
    answer_recovered p d n hash cyclic w r a b c a' b' dh dv⟩
  exact ⟨decide_eq_true valid.holderBase,decide_eq_true valid.holderBase,
    (honest_holder_first S (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a) rfl).trans
      (honest_holder_first S (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a') rfl).symm,dh⟩

/-- All other replies on either sibling run are unrestricted. -/
theorem two_siblings (b₀ c₀ a₁ c₁ : FieldWord)
    (dh : scalarAnswer a ≠ scalarAnswer a') (dv : scalarAnswer b ≠ scalarAnswer b') :
    ExactRead p d n hash w r O (A a₁ b' c₁).validity (A a' b₀ c₀).holder :=
  answer_recovered p d n hash cyclic w r a b c a' b' dh dv

variable (c' : FieldWord) (o : Packet) (v : Proof BLSScalar) (u : HolderProof BLSScalar)
local notation "T" => Front.statement (front p d n hash o.points)

/-- An arbitrary replay output, once its proof fields are identified as
honest answers. Transcript compatibility itself gives the two scalar
disequalities. The auxiliary copies of the other fields need not agree. -/
theorem from_pairs (ho : o = O) (hv : v = (A a' b' c').validity)
    (hu : u = (A a' b' c').holder)
    (vp : (compact T).TranscriptPair T o.validity v)
    (hp : (holderCompact T).TranscriptPair T o.holder u) :
    ExactRead p d n hash w r o v u := by
  subst o v u
  exact answer_recovered p d n hash cyclic w r a b c a' b' hp.2.2.2 vp.2.2.2

end DeviceBinding.SharpDate.Honest
