-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliarySelectedViews

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Socket CanonicalFourSlot AuxiliaryTrials AuxiliaryXmd

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def anchorCollision (table : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v) (a b : Obs) : Prop :=
  collideAt table (innerMessage pg v a.output) (innerMessage pg v b.output) ∨
    collideAt table (outerInput pg v table parsed a.output) (outerInput pg v table parsed b.output)

def fieldCollision (table : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v)
    (r : Option SMRound) (a b : Obs) : Prop :=
  anchorCollision pg v table parsed a b ∨
    collideAt table (b0Key (roleInput r a.binding) (roleDST r)) (b0Key (roleInput r b.binding) (roleDST r))

/-- Each collision alternative identifies the two real inputs for a selected
partner, on the original SHA table. There is no search over arbitrary inputs. -/
def selectedCollision {R : Type} (rounds : R → SMRound) (table : ByteArray → BindingDigest)
    (parsed : ParsedBindingTail pg v) (a : SelectedViews Obs limbs R) : Prop :=
  anchorCollision pg v table parsed a.original a.physical ∨
    (∃ j, anchorCollision pg v table parsed a.original (a.transfer j)) ∨
    ∃ i, fieldCollision pg v table parsed (i.map rounds) a.original (a.field i)

theorem selected_views_anchor {R : Type} (rounds : R → SMRound) (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    {T U : Nat} (z : SearchRecord Obs limbs cfg.reps T U)
    (sampled : z ∈ support (registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U)) :
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let a := selectedViews fits outside rounds score (fun o => o.binding) z
    let anchored := fun b : Obs => sharesAnchor pg v a.original.output b.output
    (∀ o : Obs × SigningLog, score o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
    changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair z) = true →
    ¬searchMiss fits outside rounds z.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) z.2.1.2 z.2.2 →
    (anchored a.physical ∧ (∀ j, anchored (a.transfer j)) ∧ ∀ i, anchored (a.field i)) ∨
      selectedCollision pg v rounds (sha outside z.2.1.2) parsed a := by
  classical
  intro fits score a anchored framed changed found
  let F := z.2.1.1
  let w := z.2.1.2
  let draws := z.2.2
  let sc := fun p : PhysicalReport Obs Obs => score p.1.1
  let rt := fun p : PhysicalReport Obs Obs => p.1.1.1.binding
  have supported := registered_family_support (profile := profile) pg v outside secret outsideShake parsed wallet log z sampled
  obtain ⟨pickT,pickF⟩ := picked_returns fits outside rounds F sc rt w draws found
  by_cases coll : selectedCollision pg v rounds (sha outside w) parsed a
  · exact Or.inr coll
  left
  refine ⟨?_,fun j => ?_,fun i => ?_⟩
  · exact ((registered_physical_round (profile := profile) pg v (fits.trans (by decide)) outside secret
      outsideShake z.1 parsed wallet log F supported (fun _ => score) w changed).2).resolve_right (fun h => coll (Or.inl h))
  · let word := transferPick fits F sc rt w draws j
    let b := F (transferWorld w (rt (F w)) j word)
    have scored : sc b = true := (transfer_partner_witness profile fits indexFits outside (joinedShake outsideShake z.1.1)
      F sc rt w j draws.1 word (pickT j)).1
    obtain ⟨s,n,hn,hshape,_⟩ := framed b.1.1 scored
    exact (registered_transfer_anchor (profile := profile) pg v indexFits fits outside secret outsideShake z.1 parsed
      wallet log F supported sc w j draws.1 word (pickT j) ⟨s,n,hn,hshape⟩).resolve_right
      (fun h => coll (Or.inr (Or.inl ⟨j,h⟩)))
  · let word := fieldPick outside rounds F sc rt w draws i
    let b := F (fieldWorld outside w (rt (F w)) (i.map rounds) word)
    have scored : sc b = true := (role_partner_witness indexFits outside F sc rt w (i.map rounds) draws.2 word (pickF i)).1
    apply (registered_role_anchor (profile := profile) pg v indexFits outside secret outsideShake z.1 parsed
      wallet log F supported sc w (i.map rounds) draws.2 word (pickF i) (framed b.1.1 scored)).resolve_right
    intro bad
    apply coll
    apply Or.inr <| Or.inr <| Exists.intro i ?_
    rcases bad with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
