-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSampleRun

/-! # What each BBS or DATE address fixes

We use the actual serialized BBS payload at its registered request.
The date point comes from a selected signed commitment in either role.
The BBS role binds the nonce through the presentation header. We do
not impose a separate digest test on that role. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)

def Names (k : Addresses) (v : BlsG1) : Prop :=
  (∃ (s : BbsPortStatement L N) (a : BbsPortFirst N),
    k = (0,bbsPortPayload (C.request p.nonce.val) s a) ∧ s.commitments C.date.position = v) ∨
  (∃ a : DateRangePortFirst C.date.digitCount,
    k = (1,C.date.payload ⟨v,p.digest,p.ds.nonce⟩ a))

def InScope (k : Addresses) := ∃ v, p.Names k v

def Clear (σ : Table) (v : BlsG1) := ∀ k, p.Names k v → σ k = none

def Covers (σ : Table) (prior : Finset Addresses) :=
  ∀ k, p.InScope k → (σ k).isSome → k ∈ prior

theorem identifies {k : Addresses} {a b : BlsG1} {q : C.Single U}
    (h : p.Names k a) (g : q.Names k b) :
    p.nonce = q.nonce ∧ a = b ∧ (k.1 = 1 → p.digest = q.digest) := by
  rcases h with ⟨s,v,rfl,ha⟩|⟨x,rfl⟩
  · rcases g with ⟨t,z,hb,ht⟩|⟨y,hy⟩
    · have eq := (C.payload_inj (s := ⟨s,p.nonce⟩) (t := ⟨t,q.nonce⟩)
          (a := v) (b := z) (congrArg Prod.snd hb)).1
      refine ⟨congrArg G9.RuntimeBbsStatement.nonce eq,?_,fun h => ?_⟩
      · exact ha.symm.trans ((congrArg
          (fun u : G9.RuntimeBbsStatement L N => u.fields.commitments C.date.position) eq).trans ht)
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
    · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst hy))
  · rcases g with ⟨t,z,hb,ht⟩|⟨y,hy⟩
    · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst hb))
    · have eq := (C.date.payload_inj (congrArg Prod.snd hy)).1
      refine ⟨?_,congrArg DateRangePortStatement.commitment eq,
        fun _ => congrArg DateRangePortStatement.digest eq⟩
      have n : octets p.nonce.val = octets q.nonce.val :=
        congrArg (fun u : DateRangePortStatement => u.nonce.val) eq
      exact Subtype.ext (by simpa only [bytes_octets] using congrArg bytes n)

theorem scalarNames (a : Announcements BlsG1 N) :
    p.Names (p.scalarKey a) (p.stmt.commitments C.date.position) :=
  Or.inl ⟨p.pub.fields a,firstPort a,rfl,rfl⟩

theorem dateNames (w : Witness BLSScalar BlsG1 U N)
    (t : PSDate.Privacy.Board C.date) :
    p.Names (p.dateAddress w t) (p.stmt.commitments C.date.position) :=
  Or.inr ⟨portDateFirst C.date (DateRange.first (dateModel C.date C.pg p.ds p.cyclic)
      (dateWitness C.date (p.op w)) t),rfl⟩

theorem clear_simulation (σ : Table)
    (clear : p.Clear σ (p.stmt.commitments C.date.position))
    (w : Witness BLSScalar BlsG1 U N) (x : BLSScalar) (ok : p.Admitted w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x) :
    p.run w σ =ᵈ p.simulator t σ :=
  (p.run_ideal w σ (fun a => clear _ (p.scalarNames a))
    (fun u => clear _ (p.dateNames w u))).trans (p.ideal_simulation w x ok t ht _)

end DeviceBinding.BbsDate.Config.Single
