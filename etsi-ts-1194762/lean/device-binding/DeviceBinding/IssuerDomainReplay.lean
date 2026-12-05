-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSeeds

/-! The BBS issuer-domain expansion uses a separate hash-to-scalar tag.
Its three public SHA reads survive every combination of BBS, transfer,
link and point-addition forks, including adaptive second-block addresses. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd AuxiliaryTransfer AuxiliaryXmd OracleComp

/-- BBS baseline API identifier followed by the domain hash-to-scalar tag. -/
def issuerDomainTag : ByteArray :=
  "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_H2G_HM2S_S2S_H2S_".toUTF8

private inductive DomainRead : ByteArray → Prop where
  | initial (msg : ByteArray) : DomainRead (b0Key msg issuerDomainTag)
  | block (seed : Nat) (round : UInt8) : DomainRead (blockKey seed round issuerDomainTag)

private theorem domain_avoids_first {key tag : ByteArray} (h : DomainRead key)
    (norm : tag.size < 256) (width : issuerDomainTag.size ≠ tag.size) : readFirst tag key = none := by
  cases eq : readFirst tag key with
  | none => rfl
  | some d =>
    have equal := (readFirst_spec tag key d).mp eq
    cases h with
    | initial msg =>
      exact (b0Key_ne_blockKey_normalized msg issuerDomainTag tag d.val 1 (by decide) norm equal).elim
    | block seed round =>
      have lengths := congrArg ByteArray.size equal
      simp only [blockKey_size] at lengths
      exact (width (Nat.add_left_cancel lengths)).elim

private theorem domain_avoids_transfer {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {key : ByteArray} (h : DomainRead key) : readTransfer limbs reps key = none := by
  cases tr : readTransfer limbs reps key with
  | none => rfl
  | some site =>
    obtain ⟨d,j,t⟩ := site
    have eq := (readTransfer_spec fits key d j t).mp tr
    cases h with
    | initial msg => exact (transferAddress_ne_b0 d j t msg issuerDomainTag eq.symm).elim
    | block seed round =>
      have lengths := congrArg ByteArray.size eq
      rw [blockKey_size, transferAddress_size] at lengths
      exact (by decide : 34 + issuerDomainTag.size ≠ 102) lengths |> False.elim

private theorem domain_read {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps)
    {key : ByteArray} (h : DomainRead key) : sha (bbsOutside outside s) w key = outside key := by
  simp only [sha, joined, domain_avoids_transfer fits h, bbsOutside, joinFirst,
    domain_avoids_first (tag := deviceFieldDST 1) h (by decide) (by decide),
    domain_avoids_first (tag := deviceFieldDST 2) h (by decide) (by decide),
    domain_avoids_first (tag := bbsTag) h (by decide) (by decide)]

/-- Issuance and verification can recompute the full 48-byte domain word in
any registered replay world. Both obtain the word at the original public table. -/
theorem issuerDomain_replay {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps)
    (payload : ByteArray) :
    fixedExpand (sha (bbsOutside outside s) w) payload issuerDomainTag =
      fixedExpand outside payload issuerDomainTag := by
  simp only [fixedExpand, domain_read fits outside s w (.initial _),
    domain_read fits outside s w (.block _ _)]

/-- Execute the actual three-query XMD program in a replay and reduce modulo
the BLS scalar order. No configured domain value enters this program. -/
theorem issuerDomain_program {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps)
    (payload : ByteArray) :
    simulateQ (Signing.Table.fixed (sha (bbsOutside outside s) w))
      (bbsScalarView <$> nativeExpand payload issuerDomainTag) =
      pure (bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))) := by
  simp [nativeExpand, expand, raw, Signing.Table.fixed, fixedExpand,
    domain_read fits outside s w (.initial _), domain_read fits outside s w (.block _ _)]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
