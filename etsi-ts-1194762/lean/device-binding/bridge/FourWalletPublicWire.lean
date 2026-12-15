-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletContext
import DeviceBinding.G1WireProjection

/-! Common four-proof frame on the six-message shared-bit registration.
The word lists remain opaque. Bounds apply before the source size check.
No interpretation of the four verification equations occurs in this file. -/
namespace DeviceBinding.AcceptedTranscript.FourWallet.Bridge
open G9 G2 G1 Socket
set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

def parts (bp dp np ep : Octets) : PresentationReadback :=
  ⟨[⟨[], bp⟩], [⟨octets "date-range/1".toUTF8, dp⟩,
              ⟨octets "pseudonym/1".toUTF8, np⟩, ⟨octets "ecdsa-pop/1".toUTF8, ep⟩]⟩

private def field (width : Nat) (s : Octets) : Octets := frameUint width s.length ++ s

/-- Flat payload in the order of four-wallet-wire, prior to the length veto. -/
def wire (bp dp np ep : Octets) : Octets :=
  [66,67,68,80,1,1,0,0] ++ field 4 bp ++ [3] ++
    field 1 (octets "date-range/1".toUTF8) ++ field 4 dp ++
    field 1 (octets "pseudonym/1".toUTF8) ++ field 4 np ++
    field 1 (octets "ecdsa-pop/1".toUTF8) ++ field 4 ep

theorem parts_frame (bp dp np ep : Octets) :
    frameAnnexPresentation (parts bp dp np ep) = wire bp dp np ep := by
  simp only [frameAnnexPresentation, parts, List.flatMap_cons, List.flatMap_nil]
  calc
    _ = ([66,67,68,80,1] : Octets) ++ frameUint 1 1 ++
      ((frameUint 2 0 ++ ([] : Octets) ++ field 4 bp) ++ []) ++ frameUint 1 3 ++
      ((field 1 (octets "date-range/1".toUTF8) ++ field 4 dp) ++
       ((field 1 (octets "pseudonym/1".toUTF8) ++ field 4 np) ++
        ((field 1 (octets "ecdsa-pop/1".toUTF8) ++ field 4 ep) ++ []))) := by rfl
    _ = _ := by
      rw [show frameUint 1 1 = [1] from rfl, show frameUint 2 0 = [0,0] from rfl,
        show frameUint 1 3 = [3] from rfl]
      simp [wire, List.append_assoc]

theorem wire_length (bp dp np ep : Octets) :
    (wire bp dp np ep).length = 62 + bp.length + dp.length + np.length + ep.length := by
  rw [← parts_frame]
  change (frameAnnexPresentation ⟨[⟨[],bp⟩], (parts bp dp np ep).plugins⟩).length = _
  rw [frameAnnexPresentation_single_length]
  change 13 + 0 + bp.length + ((5 + 12 + dp.length) + ((5 + 11 + np.length) +
    ((5 + 11 + ep.length) + 0))) = _
  omega

def Fits (bp dp np ep : Octets) : Prop :=
  bp.length ≤ 2 ^ 14 ∧ dp.length ≤ 2 ^ 20 ∧ np.length ≤ 2 ^ 20 ∧ ep.length ≤ 2 ^ 20

theorem parts_read (bp dp np ep : Octets) (h : Fits bp dp np ep) :
    (wire bp dp np ep).length ≤ 2 ^ 22 ∧
    readAnnexPresentation [0] (entries.map (·.id)) (bytes (wire bp dp np ep)) =
      some (parts bp dp np ep) := by
  obtain ⟨b,d,m,e⟩ := h
  have size : (wire bp dp np ep).length ≤ 2 ^ 22 := by rw [wire_length]; omega
  refine ⟨size, readAnnexPresentation_frame ?_ ?_ (show 1 ≤ 1 ∧ 1 ≤ 8 by decide) (show 3 ≤ 16 by decide) ?_ ?_ rfl rfl⟩
  · rw [parts_frame]; simp [bytes, octets]
  · simpa [bytes, ByteArray.size] using size
  · intro cred h
    change cred ∈ [PresentationCredential.mk [] bp] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨show 0 < 65536 by decide, by simp, b⟩
  · intro row h
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨show 12 ≤ 64 by decide, d⟩
    · exact ⟨show 11 ≤ 64 by decide, m⟩
    · exact ⟨show 11 ≤ 64 by decide, e⟩

variable (p : Parameters) (read : DisclosureScalarMap 6) (n : Nonce)

theorem registered_frame (words : BbsProofWords 6 6) (dp np ep : Octets) :
    (p.context read n).raw words dp np ep = parts words.frame dp np ep ∧
    (p.context read n).presentation words dp np ep = bytes (wire words.frame dp np ep) := by
  exact ⟨rfl, congrArg bytes (parts_frame words.frame dp np ep)⟩

/-- Use the actual credential bytes, envelope, proof order, and successful
device serialization in the public G1 output. No re-encoding of a replacement
output and no exclusion of any tape at the input. -/
theorem emitted (nym : BlsG1) (out : Transcript 6 6 1 4)
    {env : Octets} {input : ByteArray}
    (success : framePublic (p.context read n) nym out = some (env,input)) :
    ∃ (words : BbsProofWords 6 6) (dp np ep : Octets),
      env = (p.context read n).envelope words.commitments ∧
      input = bytes (wire words.frame dp np ep) := by
  rcases out with ⟨bbs,range,pmProof,device⟩
  unfold framePublic at success
  simp only [Option.bind_eq_bind, Option.pure_def] at success
  obtain ⟨eph, _, returned⟩ := Option.bind_eq_some_iff.mp success
  split at returned
  · cases Option.some.inj returned
    exact ⟨_, _, _, _, rfl, (registered_frame p read n _ _ _ _).2⟩
  · contradiction

end DeviceBinding.AcceptedTranscript.FourWallet.Bridge
