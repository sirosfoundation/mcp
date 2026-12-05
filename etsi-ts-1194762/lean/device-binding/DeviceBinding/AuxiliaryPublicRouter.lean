-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryCommonSha
import DeviceBinding.SharedShaDirectOutsource

/-! The auxiliary domains are three parts of one public SHA-256 ROM. A raw
prequery, a typed query and subsequent verification see the same cached word.
The reconstruction preserves both the observable result and the full cache. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd AuxiliaryXmd AuxiliaryTransfer

abbrev RawRole (limbs reps : Nat) := TransferKey limbs reps ⊕ (BindingDigest ⊕ BindingDigest)

def byteOf {limbs reps : Nat} : RawRole limbs reps → ByteArray
  | .inl (d,j,t) => transferAddress d j t
  | .inr (.inl d) => blockKey d.val 1 (deviceFieldDST 1)
  | .inr (.inr d) => blockKey d.val 1 (deviceFieldDST 2)

def readRole (limbs reps : Nat) (k : ByteArray) : Option (RawRole limbs reps) := do
  if let some tr := readTransfer limbs reps k then return .inl tr
  if let some d := readFirst (deviceFieldDST 1) k then return .inr (.inl d)
  return .inr (.inr (← readFirst (deviceFieldDST 2) k))

theorem role_bytes {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (r : RawRole limbs reps) :
    readRole limbs reps (byteOf r) = some r := by
  rcases r with ⟨d,j,t⟩ | (d | d)
  · simp [readRole, byteOf, (readTransfer_spec fits _ d j t).mpr rfl]
  · let k := blockKey d.val 1 (deviceFieldDST 1)
    have link := (readFirst_spec (deviceFieldDST 1) k d).mpr rfl
    have tr : readTransfer limbs reps k = none := by
      cases ht : readTransfer limbs reps k with
      | none => rfl
      | some x =>
        obtain ⟨e,j,t⟩ := x
        exact (transfer_not_xmd_block e j t d.val 1 _ (by decide : deviceFieldDST 1 ∈ publicXmdTags)
          ((readTransfer_spec fits k e j t).mp ht).symm).elim
    change readRole limbs reps k = _
    simp [readRole,tr,link]
  · let k := blockKey d.val 1 (deviceFieldDST 2)
    have pa := (readFirst_spec (deviceFieldDST 2) k d).mpr rfl
    have tr : readTransfer limbs reps k = none := by
      cases ht : readTransfer limbs reps k with
      | none => rfl
      | some x =>
        obtain ⟨e,j,t⟩ := x
        exact (transfer_not_xmd_block e j t d.val 1 _ (by decide : deviceFieldDST 2 ∈ publicXmdTags)
          ((readTransfer_spec fits k e j t).mp ht).symm).elim
    have link : readFirst (deviceFieldDST 1) k = none := by
      cases hl : readFirst (deviceFieldDST 1) k with
      | none => rfl
      | some e =>
        have len := congrArg ByteArray.size ((readFirst_spec _ k e).mp hl)
        simp only [k, blockKey_size] at len
        exact (by decide : (deviceFieldDST 2).size ≠ (deviceFieldDST 1).size) (Nat.add_left_cancel len) |>.elim
    change readRole limbs reps k = _
    simp [readRole,tr,link,pa]

theorem role_sound {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (k : ByteArray) (r : RawRole limbs reps)
    (h : readRole limbs reps k = some r) : k = byteOf r := by
  cases ht : readTransfer limbs reps k with
  | some site =>
    obtain ⟨d,j,t⟩ := site
    simp [readRole, ht] at h
    subst r
    exact (readTransfer_spec fits _ _ _ _).mp ht
  | none =>
    cases hl : readFirst (deviceFieldDST 1) k with
    | some d =>
      simp [readRole,ht,hl] at h
      subst r
      exact (readFirst_spec _ _ _).mp hl
    | none =>
      cases hp : readFirst (deviceFieldDST 2) k with
      | none => simp [readRole,ht,hl,hp] at h
      | some d =>
        simp [readRole,ht,hl,hp] at h
        subst r
        exact (readFirst_spec _ _ _).mp hp

def cell {limbs reps : Nat} (w : World limbs reps) : RawRole limbs reps → BindingDigest
  | .inl (d,j,t) => w.1 (d,j) t
  | .inr (.inl d) => w.2.1 d
  | .inr (.inr d) => w.2.2 d

/-- Raw-role cells and the product used for the joint count are in
bijection, with no padding or other unused coordinates. -/
def coordinates (limbs reps : Nat) : World limbs reps ≃ (RawRole limbs reps → BindingDigest) where
  toFun := cell
  invFun := fun f => (fun (d,j) t => f (.inl (d,j,t)), fun d => f (.inr (.inl d)), fun d => f (.inr (.inr d)))
  left_inv := fun _ => rfl
  right_inv := by intro f; funext r; rcases r with ⟨_,_,_⟩ | (_ | _) <;> rfl

theorem dispatch {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World limbs reps) (k : ByteArray) :
    sha outside w k = ((readRole limbs reps k).map (cell w)).getD (outside k) := by
  cases tr : readTransfer limbs reps k with
  | some site =>
    obtain ⟨d,j,t⟩ := site
    simp [sha, joined, tr, readRole,cell]
  | none =>
    rw [at_link fits]
    cases hl : readFirst (deviceFieldDST 1) k with
    | some d => simp [joinFirst,readRole,tr,hl,cell]
    | none =>
      cases hp : readFirst (deviceFieldDST 2) k with
      | none => simp [joinFirst,joined,readRole,tr,hl,hp]
      | some d => simp [joinFirst,joined,readRole,tr,hl,hp,cell]

abbrev RoleOracle (limbs reps : Nat) := RawRole limbs reps →ₒ BindingDigest
abbrev Routed (limbs reps : Nat) := unifSpec + (RoleOracle limbs reps + PublicDigestSpec)

noncomputable def encoding {limbs reps : Nat} (fits : limbs * reps ≤ 65536) :
    RandomOracleEncoding (RoleOracle limbs reps) ByteArray BindingDigest :=
  RandomOracleEncoding.ofSplit (Tail := fun _ => Unit) byteOf (readRole limbs reps)
    (fun {_ _} h => (role_sound fits _ _ h).symm)
    (fun r => by rw [role_bytes fits r]; rfl)
    (fun _ => { toFun := fun d => (d, ()), invFun := Prod.fst, left_inv := fun _ => rfl,
                right_inv := fun ⟨_, ()⟩ => rfl })

/-- An adaptive client, including a live byte signer or registered verifier
lowered to raw calls, can query the public and typed ports in any order.
Starting empty, both worlds return the same output and raw cache law. -/
theorem public_and_typed {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp (Routed limbs reps) A) :
    let E := encoding fits
    (simulateQ E.singleImpl P).run ∅ =ᵈ (do
      let z ← (simulateQ E.typedImpl P).run (∅,∅)
      let full ← E.fill z.2
      pure (z.1,full)) := by
  apply (encoding fits).singleImpl_run_evalDistEq_typedImpl_fill_of_injective
  intro r s same
  exact Option.some.inj ((role_bytes fits r).symm.trans ((congrArg (readRole limbs reps) same).trans (role_bytes fits s)))

private def rawPort (limbs reps : Nat) : QueryImpl Raw (OracleComp (Routed limbs reps))
  | .inl n => (Routed limbs reps).query (.inl n)
  | .inr key => (Routed limbs reps).query (.inr (.inr key))

private theorem preserve_raw {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) :
    simulateQ (encoding fits).encodeImpl (simulateQ (rawPort limbs reps) P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    cases t <;> rfl

/-- Apply the exact law directly to the ordinary one-public-SHA experiment
which starts with an empty table. The client's random draws remain live.
The right-hand side reconstructs even previously queried canonical words. -/
theorem raw_program {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) :
    let E := encoding fits
    (fun z : A × Cache => (z.1,(⟨z.2⟩ : PublicDigestSpec.QueryCache))) <$> runPublic P (fun _ => none) =ᵈ (do
      let z ← (simulateQ E.typedImpl (simulateQ (rawPort limbs reps) P)).run (∅,∅)
      let full ← E.fill z.2
      pure (z.1,full)) := by
  dsimp only
  have cache : (fun z : A × Cache => (z.1,(⟨z.2⟩ : PublicDigestSpec.QueryCache))) <$> runPublic P (fun _ => none) =
      (simulateQ PublicDigestSpec.romImpl P).run ⟨fun _ => none⟩ := publicDigest_cache P _
  rw [cache, ← preserve_raw fits P,
    (encoding fits).simulateQ_romImpl_simulateQ_encodeImpl, preserve_raw fits P]
  exact public_and_typed fits _

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
