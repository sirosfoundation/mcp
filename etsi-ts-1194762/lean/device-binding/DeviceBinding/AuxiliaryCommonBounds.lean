-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryCommonSha
import DeviceBinding.AuxiliaryXmdSigned

/-! Conditional transfer, link and PA counts for one supported response
table of the entire registered experiment. Every auxiliary slice passes
the same physical signed output and original log to the score. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd

noncomputable def transferRare {A : Type} {limbs reps bits : Nat} (fits : bits ≤ 256)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (link pa : SeedTable) (j : Fin limbs) (h : Nat) : Finset (AuxiliaryTransfer.Blocks limbs reps) :=
  let out := fun b => F (b,link,pa)
  let acc := Finset.univ.filter fun b => score (out b) = true
  let pick := fun b => (root (out b),j)
  acc.filter fun c => (usable acc pick
    (fun x w => limbChallenge bits fits w ≠ limbChallenge bits fits (x (pick x))) c).card ≤ h

noncomputable def linkRare {A : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (b : AuxiliaryTransfer.Blocks limbs reps) (pa : SeedTable) (h : Nat) :=
  rareTables (AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 2) pa) b) (deviceFieldDST 1)
    (fun l => F (b,l,pa)) score (fun a => roleInput none (root a)) h

noncomputable def paRare {A : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (b : AuxiliaryTransfer.Blocks limbs reps) (l : SeedTable) (i : SMRound) (h : Nat) :=
  rareTables (AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 1) l) b) (deviceFieldDST 2)
    (fun p => F (b,l,p)) score (fun a => roleInput (some i) (root a)) h

/-- Each fiber count fixes precisely the other independent domains. The
private program is chosen once for all fibers, after the supported table
is given. No independence of accepting or signing behavior is assumed. -/
theorem signed_slices {A : Type} {limbs reps bits q : Nat} (fits : bits ≤ 256) (indexFits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (score : A × SigningLog → Bool) (root : A × SigningLog → BindingDigest)
    (F : World limbs reps → A × SigningLog) (supported : F ∈ support (signedOutputs outside secret shake P log))
    (ht hx : Nat) :
    (∀ l p j, Fintype.card (TransferBlock reps) * (transferRare fits F score root l p j ht).card ≤
      Fintype.card (AuxiliaryTransfer.Blocks limbs reps) * (q+1) * ((2^(256-bits))^reps + ht)) ∧
    (∀ b p, Fintype.card BindingDigest * (linkRare outside F score root b p hx).card ≤
      Fintype.card SeedTable * (q+1) * (fieldFiberBound+hx)) ∧
    (∀ b l i, Fintype.card BindingDigest * (paRare outside F score root b l i hx).card ≤
      Fintype.card SeedTable * (q+1) * (fieldFiberBound+hx)) := by
  obtain ⟨client,spent,law⟩ := one_private_tape outside secret shake P log budget F supported
  constructor
  · intro l p j
    let remainder := joinFirst (joinFirst outside (deviceFieldDST 1) l) (deviceFieldDST 2) p
    have same (b) : AuxiliaryTransfer.run client (AuxiliaryTransfer.joined remainder b) = F (b,l,p) :=
      law (b,l,p)
    have bound := AuxiliaryTransfer.raw_few_partners (reps := reps) fits remainder client score (fun a => (root a,j)) ht spent
    simpa only [transferRare, same] using bound
  constructor
  · intro b p
    let remainder := AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 2) p) b
    have same (l) : AuxiliaryTransfer.run client (joinFirst remainder (deviceFieldDST 1) l) = F (b,l,p) := by
      rw [← at_link indexFits outside (b,l,p)]
      exact law _
    have bound := AuxiliaryXmd.raw_few_partners client remainder (deviceFieldDST 1) score (fun a => roleInput none (root a)) q hx spent
    simpa only [linkRare, rareTables, same] using bound
  · intro b l i
    let remainder := AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 1) l) b
    have same (p) : AuxiliaryTransfer.run client (joinFirst remainder (deviceFieldDST 2) p) = F (b,l,p) := by
      rw [← at_pa indexFits outside (b,l,p)]
      exact law _
    have bound := AuxiliaryXmd.raw_few_partners client remainder (deviceFieldDST 2) score (fun a => roleInput (some i) (root a)) q hx spent
    simpa only [paRare, rareTables, same] using bound

private def selectedSection {W C I : Type} [Fintype W] [DecidableEq C] (view : W ≃ C × I)
    (bad : I → Finset C) := Finset.univ.filter fun w => (view w).1 ∈ bad (view w).2

private theorem whole_count {W C I : Type} [Fintype W] [Fintype C] [Fintype I] [DecidableEq C]
    (view : W ≃ C × I) (bad : I → Finset C) (n b : Nat)
    (slices : ∀ i, n * (bad i).card ≤ Fintype.card C * b) :
    n * (selectedSection view bad).card ≤ Fintype.card W * b := by
  classical
  have count : (selectedSection view bad).card = (Finset.univ.sigma bad).card := by
    apply Finset.card_bij (fun w _ => ⟨(view w).2,(view w).1⟩)
    · intro w hw
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    · intro w _ u _ same
      apply view.injective
      exact Prod.ext (congrArg (fun x : Σ _ : I, C => x.2) same) (congrArg Sigma.fst same)
    · rintro ⟨i,c⟩ h
      refine ⟨view.symm (c,i), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by simpa only [Equiv.apply_symm_apply] using (Finset.mem_sigma.mp h).2⟩
      · simp
  rw [count, Finset.card_sigma, Finset.mul_sum, Fintype.card_congr view, Fintype.card_prod]
  exact (Finset.sum_le_sum (fun i _ => slices i)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]; ring)

private theorem family_count {I W : Type} [Fintype I] [DecidableEq W] (bad : I → Finset W)
    (n b : Nat) (bound : ∀ i, n * (bad i).card ≤ b) :
    n * (Finset.univ.biUnion bad).card ≤ Fintype.card I * b := by
  calc
    _ ≤ n * ∑ i, (bad i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = _ := Finset.mul_sum ..
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => bound i)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul])

private def linkView {B S : Type} : B × S × S ≃ S × (B × S) where
  toFun := fun (b,l,p) => (l,b,p)
  invFun := fun (l,b,p) => (b,l,p)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def paView {B S : Type} : B × S × S ≃ S × (B × S) where
  toFun := fun (b,l,p) => (p,b,l)
  invFun := fun (p,b,l) => (b,l,p)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Count a single set of original tables on which any required role lacks
enough partners. Choose an empty PA index type for shared-bit, or all 128
rounds for separate-PA. The two thresholds can be tuned independently. -/
theorem signed_union {A R : Type} [Fintype R] (rounds : R → SMRound) {limbs reps bits q : Nat}
    (fits : bits ≤ 256) (indexFits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (score : A × SigningLog → Bool) (root : A × SigningLog → BindingDigest)
    (F : World limbs reps → A × SigningLog) (supported : F ∈ support (signedOutputs outside secret shake P log))
    (ht hx : Nat) :
    let tr := fun j => (Finset.univ : Finset (World limbs reps)).filter fun w =>
      w.1 ∈ transferRare fits F score root w.2.1 w.2.2 j ht
    let link := (Finset.univ : Finset (World limbs reps)).filter fun w => w.2.1 ∈ linkRare outside F score root w.1 w.2.2 hx
    let pa := fun i => (Finset.univ : Finset (World limbs reps)).filter fun w => w.2.2 ∈ paRare outside F score root w.1 w.2.1 (rounds i) hx
    let Nt := Fintype.card (TransferBlock reps)
    let Nx := Fintype.card BindingDigest
    let Bt := (q+1) * ((2^(256-bits))^reps + ht)
    let Bx := (q+1) * (fieldFiberBound+hx)
    Nt * Nx * ((Finset.univ.biUnion tr) ∪ link ∪ (Finset.univ.biUnion pa)).card ≤
      Fintype.card (World limbs reps) * (limbs * Bt * Nx + (1+Fintype.card R)*Bx*Nt) := by
  intro tr link pa nt nx bt bx
  let m := Fintype.card (World limbs reps)
  obtain ⟨ts,ls,ps⟩ := signed_slices fits indexFits outside secret shake P log budget score root F supported ht hx
  have t (j) : nt * (tr j).card ≤ m * bt := by
    apply whole_count (Equiv.refl (World limbs reps)) (fun lp => transferRare fits F score root lp.1 lp.2 j ht) nt bt
    intro lp
    exact (ts lp.1 lp.2 j).trans_eq (Nat.mul_assoc ..)
  have l : nx * link.card ≤ m * bx := by
    apply whole_count linkView (fun bp => linkRare outside F score root bp.1 bp.2 hx) nx bx
    intro bp
    exact (ls bp.1 bp.2).trans_eq (Nat.mul_assoc ..)
  have p (i) : nx * (pa i).card ≤ m * bx := by
    apply whole_count paView (fun bl => paRare outside F score root bl.1 bl.2 (rounds i) hx) nx bx
    intro bl
    exact (ps bl.1 bl.2 (rounds i)).trans_eq (Nat.mul_assoc ..)
  have tAll : nt * (Finset.univ.biUnion tr).card ≤ limbs * (m*bt) := by
    simpa only [Fintype.card_fin] using family_count tr nt (m*bt) t
  have pAll := family_count pa nx (m*bx) p
  have size := (Finset.card_union_le (Finset.univ.biUnion tr ∪ link) (Finset.univ.biUnion pa)).trans
    (Nat.add_le_add_right (Finset.card_union_le (Finset.univ.biUnion tr) link) _)
  calc
    _ ≤ nt * nx * (((Finset.univ.biUnion tr).card + link.card) + (Finset.univ.biUnion pa).card) := Nat.mul_le_mul_left _ size
    _ = nx * (nt * (Finset.univ.biUnion tr).card) + nt * (nx * link.card) + nt * (nx * (Finset.univ.biUnion pa).card) := by ring
    _ ≤ nx * (limbs * (m*bt)) + nt * (m*bx) + nt * (Fintype.card R * (m*bx)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ tAll) (Nat.mul_le_mul_left _ l)) (Nat.mul_le_mul_left _ pAll)
    _ = m * _ := by ring

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
