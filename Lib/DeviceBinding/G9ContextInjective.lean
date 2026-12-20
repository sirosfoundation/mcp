-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedRequest

namespace DeviceBinding.AcceptedTranscript.G9.Indexed

/-! The checks use the framed context, not a second freely chosen request.
The leading length is parsed within its width. The final field needs
no additional width premise once the two tails agree. -/

private theorem fields {a b c d : Octets} (p q t : Octets)
    (ha : a.length < 256 ^ 4) (hc : c.length < 256 ^ 4)
    (h : p ++ (q ++ (frameUint 4 a.length ++ a)) ++ (t ++ (frameUint 4 b.length ++ b)) =
      p ++ (q ++ (frameUint 4 c.length ++ c)) ++ (t ++ (frameUint 4 d.length ++ d))) :
    a = c ∧ b = d := by
  simp only [List.append_assoc] at h
  have rest := List.append_cancel_left (List.append_cancel_left h)
  obtain ⟨len,tail⟩ := List.append_inj rest (by simp [frameUint_length])
  have same := congrArg unsigned len
  rw [unsigned_frameUint 4 _ ha,unsigned_frameUint 4 _ hc] at same
  obtain ⟨ha',hb⟩ := List.append_inj tail same
  exact ⟨ha',(List.append_inj (List.append_cancel_left hb) (by simp [frameUint_length])).2⟩

theorem context_injective {a b c d : Octets}
    (ha : a.length < 256 ^ 4) (hc : c.length < 256 ^ 4)
    (h : frameRequestContext a b = frameRequestContext c d) :
    a = c ∧ b = d :=
  fields _ _ _ ha hc h

theorem audience_fits {r : AnnexPresentationRequest} (h : r.checkWidths = true) :
    r.audience.length < 256 ^ 4 := by
  unfold AnnexPresentationRequest.checkWidths at h
  have lim := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.1
  omega

theorem sameRequest {r s : AnnexPresentationRequest}
    (hr : r.checkWidths = true) (hs : s.audience.length < 256 ^ 4)
    (same : r.context = s.context) :
    r.audience = s.audience ∧ r.body = s.body :=
  context_injective (audience_fits hr) hs same

end DeviceBinding.AcceptedTranscript.G9.Indexed
