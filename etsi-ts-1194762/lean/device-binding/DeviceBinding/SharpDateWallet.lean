-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateCredential
import DeviceBinding.SharpDateCall

/-! A typed logical challenge profile for the one-hidden-attribute extension.
The singleton ordered position and empty disclosure set are fixed by the type.
The two core addresses contain only public data. A third tag embeds the
unchanged DATE payload. This specifies no octet encoding of a BBS# credential.
The issuer exponent is an input to the keyed check alone. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp

abbrev Request := DateRangePortConfig 1
abbrev Digest := Parameters → Request → PluginNonce → BlsG1 → BindingDigest

structure Points where
  A : BlsG1
  B : BlsG1
  D : BlsG1
  blinded : BlsG1
  commitment : BlsG1

structure Front where
  params : Parameters
  request : Request
  nonce : PluginNonce
  digest : BindingDigest
  points : Points

inductive Address
  | holder (f : Front) (first : BlsG1)
  | validity (f : Front) (first : BlsG1 × BlsG1 × BlsG1)
  | date (payload : ByteArray)

structure Packet where
  points : Points
  holder : HolderProof BLSScalar
  validity : Proof BLSScalar
  date : DateProof

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (H : Address → FieldWord)

def front (v : Points) : Front := ⟨p,d,n,hash p d n v.commitment,v⟩

def Front.statement (f : Front) : Public :=
  ⟨f.params.issuer,f.nonce,f.points.A,f.points.B,f.points.D,f.points.blinded,
    f.points.commitment,f.params.holderBase,f.params.constantPoint,
    f.params.attributeBase,f.params.pg⟩

def Front.dateView (f : Front) : DateRangePortStatement :=
  ⟨f.points.commitment,f.digest,f.nonce⟩

def walletPoints (w : Credential) (t : Coins) (rho : BLSScalar) : Points :=
  let s := prepare p w t n rho
  ⟨s.A,s.B,s.D,s.holderBlind,s.C⟩

def keyedCheck (x : BLSScalar) (v : Points) : Bool :=
  decide (p.issuerBase ≠ 0 ∧ p.issuer ≠ 0 ∧ p.issuer = x • p.issuerBase ∧ v.B = x • v.A)

def verify (x : BLSScalar) (o : Packet) : Bool :=
  let f := front p d n hash o.points
  let s := f.statement
  keyedCheck p x o.points &&
    decide (s.holderBlind ≠ 0 ∧ s.C ≠ 0) &&
    (holderCompact s).accepts s o.holder
      (scalarAnswer (H (.holder f (holderFirst s o.holder)))) &&
    (compact s).accepts s o.validity
      (scalarAnswer (H (.validity f (firstMessage s o.validity)))) &&
    verifyDate d p.pg f.dateView (H ∘ Address.date) o.date

variable (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)

def wallet : Packet :=
  let v := walletPoints p n w t rho
  let f := front p d n hash v
  let a := H (.holder f (t.holderMask • p.holderBase))
  let b := H (.validity f (representation f.statement t.mask))
  ⟨v,honestHolder (w.holder + t.shift) t.holderMask (scalarAnswer a),
    honestProof (secrets w t rho) t.mask (scalarAnswer b),
    presentDate d p.pg f.dateView cyclic (w.value,rho) tape (H ∘ Address.date)⟩

/-- All eligibility checks precede the three reads. -/
structure Eligible (x : BLSScalar) : Prop where
  issued : Issued p w x
  issuer : x ≠ 0
  holder : w.holder ≠ 0
  blind : w.holder + t.shift ≠ 0
  point : w.value • p.pg.Y0 + rho • p.pg.Y1 ≠ 0
  lower : d.lo ≤ w.value.val
  upper : w.value.val ≤ d.hi

local notation "O" => wallet p d n hash H cyclic w t rho tape
local notation "V" => walletPoints p n w t rho
local notation "F" => front p d n hash V
local notation "S" => prepare p w t n rho

theorem sameOpening :
    (F).statement = S ∧ Opens p.pg (F).dateView.commitment (w.value,rho) ∧
    message (secrets w t rho) = w.value ∧ opening (secrets w t rho) = rho := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact neg_neg w.value
  · exact neg_neg rho

theorem readback :
    holderFirst (F).statement (O).holder = t.holderMask • p.holderBase ∧
    firstMessage (F).statement (O).validity = representation (F).statement t.mask ∧
    readKey d p.pg (F).dateView (O).date =
      dateKey d p.pg (F).dateView cyclic (w.value,rho) tape := by
  refine ⟨honest_holder_first S (w.holder + t.shift) t.holderMask _ rfl,
    honest_first S _ t.mask _ (represents_honest p w t n rho),date_readback _ _ _ _ _ _ _⟩

theorem complete (x : BLSScalar) (ok : Eligible p d w t rho x) :
    verify p d n hash H x O = true := by
  have K := keyed p w t n rho x ok.issued
  obtain ⟨h,b,_⟩ := readback p d n hash H cyclic w t rho tape
  have pk : p.issuer ≠ 0 := ok.issued.key.symm ▸ smul_ne_zero ok.issuer ok.issued.issuerBase
  have blind : (F).statement.holderBlind ≠ 0 := smul_ne_zero ok.blind ok.issued.holderBase
  have vk : keyedCheck p x V = true :=
    decide_eq_true ⟨ok.issued.issuerBase,pk,ok.issued.key,K.2.2⟩
  change (((keyedCheck p x V && decide ((F).statement.holderBlind ≠ 0 ∧ (F).statement.C ≠ 0)) &&
    (holderCompact (F).statement).accepts (F).statement (O).holder
      (scalarAnswer (H (.holder F (holderFirst (F).statement (O).holder)))) &&
    (compact (F).statement).accepts (F).statement (O).validity
      (scalarAnswer (H (.validity F (firstMessage (F).statement (O).validity))))) &&
    verifyDate d p.pg (F).dateView (H ∘ Address.date) (O).date) = true
  rw [h,b]
  simp only [Bool.and_eq_true, CompactFS.accepts]
  exact ⟨⟨⟨⟨vk,decide_eq_true ⟨blind,ok.point⟩⟩,
    decide_eq_true ok.issued.holderBase,decide_eq_true rfl⟩,
    decide_eq_true ⟨K.1,K.2.1⟩,decide_eq_true rfl⟩,
    date_accepts d p.pg (F).dateView cyclic (w.value,rho) tape
      (H ∘ Address.date) rfl ok.lower ok.upper⟩

end DeviceBinding.SharpDate
