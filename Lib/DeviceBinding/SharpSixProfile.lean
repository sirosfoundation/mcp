-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateSelectedSix
import DeviceBinding.SharpVecRegistration
import DeviceBinding.SharpVecClient

/-! A keyed installation on the six-message DATE comparison. This
typed test reuses provisioned points for a functional check. It makes
no claim about independence of their discrete logarithms. The issuer
and holder bases are distinct by the provisioning conditions. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

def vector : Socket.Credential.SharpVec.Layout 6 2 1 :=
  ⟨DatePm.Ordered.slots,by decide,fun _ => 0,by decide,by
    change [(0 : Fin 6)].Disjoint [1,2]
    simp⟩

def policy : Policy 6 BLSScalar :=
  ⟨fun M _ => decide (M 1 ≠ 0 ∧ M 2 ≠ 0),id⟩

def context (pk : BlsG1) : Octets :=
  0x23 :: (octets "DATE/1".toUTF8 ++ octets (encodeBlsG1Point pk.val))

theorem context_injective : Function.Injective context := by
  intro u v h
  have E := List.append_cancel_left (List.cons.inj h).2
  apply Subtype.ext
  apply encodeBlsG1Point_injective
  simpa only [bytes_octets] using congrArg bytes E

variable (p : Parameters)

def registration : Registration 6 2 1 BLSScalar where
  issuerBase := p.bp₁
  holderBase := p.op
  attributeBase := p.gen.H
  layout _ := vector
  date _ := DatePm.Example.datePort
  pg := p.ped
  constantPoint _ := p.gen.Q1
  domain := context
  policy _ := policy
  issuer_ne := fun eq => (readBlsG1_checked p.bpRead).2.1 rfl (congrArg Subtype.val eq)
  holder_ne := p.op_ne
  distinct := Ne.symm p.op_diff
  cyclic := p.cyclic

def install (k : BLSScalarˣ) : Config 6 2 1 := (registration p).parameters k

def recipe : Digest 6 2 1 :=
  fun q n _ => digestAt p.digest q.domain n

theorem key_context (k : BLSScalarˣ) :
    Setup (install p k) k ∧ (install p k).domain = context (install p k).issuer ∧
    (install p k).bases.issuerBase ≠ (install p k).bases.holderBase :=
  ⟨(registration p).setup k,rfl,(registration p).distinct⟩

theorem contexts (k : BLSScalarˣ) (pk : VectorKey) (n : Nonce) :
    (install p k).domain ≠ (bb p n).context ∧ (install p k).domain ≠ (pp p pk).context := by
  exact ⟨fun eq => (by decide : (0x23 : UInt8) ≠ 0x42) (List.cons.inj eq).1,
    fun eq => (by decide : (0x23 : UInt8) ≠ 0x50) (List.cons.inj eq).1⟩

theorem context_changes : Function.Injective (fun k => (install p k).domain) :=
  fun _ _ h => (registration p).changed_issuer (context_injective h)

theorem aligned (k : BLSScalarˣ) (pk : VectorKey) (n : Nonce) :
    let q := install p k
    q.bases.pg = p.ped ∧ (bb p n).pg = q.bases.pg ∧ (pp p pk).pg = q.bases.pg ∧
    q.layout.pos = (bb p n).indexes ∧ q.layout.pos = (pp p pk).pos ∧
    List.ofFn q.layout.pos = [1,2] ∧ q.layout.rev = (pp p pk).rev ∧
    List.ofFn q.layout.rev = [0] ∧ q.date = (bb p n).date ∧ q.date = (pp p pk).date ∧
    q.date.position = 0 ∧ q.layout.pos q.date.position = 1 ∧
    q.date.lo = 0 ∧ q.date.hi = 40176 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem digest (k : BLSScalarˣ) (i : Challenge) (shown : Fin 1 → BLSScalar) (v : Points) :
    recipe p (install p k) (packed i) shown v =
      digestAt p.digest (context (install p k).issuer) (packed i) v := rfl

end DeviceBinding.DateComparison.Six.Sharp
