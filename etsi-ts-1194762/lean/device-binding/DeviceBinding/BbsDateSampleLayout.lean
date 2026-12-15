-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSample
import DeviceBinding.BbsDateTable

/-! # Registration of the simulated public statement with the two live slots

These are layout and encoding conditions. They do not assume any
acceptance, distributional comparison or lookup property. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
  (w : Witness BLSScalar BlsG1 U N)

structure Registered where
  layout : ∀ a, BbsLayout p.pub.request (p.pub.fields a) p.stmt
  bp : C.setup.bp2 = p.stmt.bp₂
  pk : C.issuer.point = p.stmt.pk
  raw : ∀ a, bbsSocketDisclosures L ((p.pub.fields a).native p.pub.request) =
    p.disclosed.map (fun x => (x.1,C.encode x.2))
  nodup : (p.disclosed.map Prod.fst).Nodup
  hidden : (p.disclosed.map Prod.fst).Disjoint (List.ofFn C.indexes)

/-- The proof fields are placeholders overwritten by the response routine. -/
def shell (a : Announcements BlsG1 N) : Packet L N Msg :=
  ⟨⟨p.pub.fields a,p.nonce⟩,⟨0,0,0,[],[],0⟩,⟨0,[]⟩,p.digest,p.disclosed⟩

variable (reg : p.Registered) {x : BLSScalar} (ok : p.Admitted w x)
  (r : Nonzero BLSScalar × Nonzero BLSScalar)
  (m : Masks BLSScalar U N) (t : PSDate.Privacy.Board C.date)

def prepare (h : p.Registered) (valid : p.Admitted w x)
    (r : Nonzero BLSScalar × Nonzero BLSScalar) (m : Masks BLSScalar U N) (t : PSDate.Privacy.Board C.date) :
    C.Prepared U where
  packet := p.shell (first p.stmt w r m)
  checks := ⟨rfl,h.raw _,h.nodup,h.hidden⟩
  stmt := p.stmt
  layout := h.layout _
  bp := h.bp
  pk := h.pk
  holder := w
  issued := ⟨x,valid.related⟩
  r := r
  mask := m
  A := rfl
  B := rfl
  D := rfl
  lower := valid.lo
  upper := valid.hi
  cyclic := p.cyclic
  tape := t


theorem prepared_ops :
    (p.prepare w reg ok r m t).opening = p.op w ∧
    C.dateView (p.prepare w reg ok r m t).packet = p.ds ∧
    (p.prepare w reg ok r m t).queries 0 = p.scalarKey (first p.stmt w r m) :=
  by exact ⟨rfl,rfl,rfl⟩

theorem prepared_packet (a b : FieldWord) :
    ((p.prepare w reg ok r m t).reply (Prepared.answers a b),Prepared.answers a b) =
      p.pack (first p.stmt w r m) (respond w r (scalarAnswer a) m) a
        (dateProof C.date C.pg p.ds p.cyclic (p.op w) t (scalarAnswer b),b) := by rfl


include ok in
theorem coordinate :
    C.indexes C.date.position =
      (reg.layout (first p.stmt w r m)).hidden (p.stmt.indices C.date.position) ∧
    Opens C.pg p.ds.commitment (p.op w) :=
  by
    refine ⟨(reg.layout (first p.stmt w r m)).committed _,?_⟩
    rw [ok.pedersen]
    exact ok.related.opens _

end DeviceBinding.BbsDate.Config.Single
