-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordAcceptance
import Mathlib.Algebra.Field.ZMod

/-! # Independent octets and OS2IP for the BBS/date holder -/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

set_option exponentiation.threshold 512

/-- The first byte is most significant, as in big-endian OS2IP. -/
def os2ip : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat * 256 ^ rest.length + os2ip rest

/-- OS2IP is also the conventional left-to-right multiply-and-add fold. -/
theorem os2ip_foldl (bytes : List UInt8) :
    bytes.foldl (fun (acc : Nat) b => acc * 256 + b.toNat) 0 = os2ip bytes := by
  have loop (bytes : List UInt8) (acc : Nat) :
      bytes.foldl (fun (z : Nat) b => z * 256 + b.toNat) acc = acc * 256 ^ bytes.length + os2ip bytes := by
    induction bytes generalizing acc with
    | nil => simp [os2ip]
    | cons b rest ih =>
      rw [List.foldl_cons, ih]
      simp only [os2ip, List.length_cons, pow_succ]
      ring
  simpa only [zero_mul, zero_add] using loop bytes 0

private def byteFin : UInt8 ≃ Fin 256 where
  toFun := UInt8.toFin
  invFun := UInt8.ofFin
  left_inv := fun b => by simp
  right_inv := fun i => by simp

private def octetUncons (n : Nat) : List.Vector UInt8 (n + 1) ≃ UInt8 × List.Vector UInt8 n where
  toFun bytes := (bytes.head, bytes.tail)
  invFun p := List.Vector.cons p.1 p.2
  left_inv := List.Vector.cons_head_tail
  right_inv p := by simp

/-- Big-endian positional coding is a bijection even when the first octet is zero. -/
def octetWordEquiv : (n : Nat) → List.Vector UInt8 n ≃ Fin (256 ^ n)
  | 0 =>
    { toFun := fun _ => 0
      invFun := fun _ => List.Vector.nil
      left_inv := fun v => (List.Vector.eq_nil v).symm
      right_inv := fun i => by
        apply Fin.ext
        have hi : i.val < 1 := i.isLt
        change 0 = i.val
        omega }
  | n + 1 => (octetUncons n).trans ((Equiv.prodCongr byteFin (octetWordEquiv n)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' (256 : Nat) n).symm)))

@[simp] theorem octetWordEquiv_val (n : Nat) (bytes : List.Vector UInt8 n) :
    (octetWordEquiv n bytes).val = os2ip bytes.toList := by
  induction n with
  | zero =>
    rw [List.Vector.eq_nil bytes]
    rfl
  | succ n ih =>
    rw [← List.Vector.cons_head_tail bytes]
    change ((finCongr (pow_succ' (256 : Nat) n).symm (finProdFinEquiv (byteFin (List.Vector.cons bytes.head bytes.tail).head,
      octetWordEquiv n (List.Vector.cons bytes.head bytes.tail).tail))).val) = _
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, List.Vector.head_cons, List.Vector.tail_cons,
      byteFin, Equiv.coe_fn_mk, UInt8.toFin_val, ih, List.Vector.toList_cons, os2ip, List.Vector.toList_length]
    ac_rfl

/-- The library's vector sampler gives exactly 48 independent uniform `UInt8` draws,
retaining their order. -/
theorem uniformOctets_toList (n : Nat) :
    (List.Vector.toList <$> ($ᵗ List.Vector UInt8 n)) =ᵈ OracleComp.replicate n ($ᵗ UInt8) := by
  induction n with
  | zero =>
    rw [OracleComp.replicate_zero]
    have h : (fun _ : List.Vector UInt8 0 => ([] : List UInt8)) = List.Vector.toList := by
      funext v
      rw [List.Vector.eq_nil v]
      rfl
    rw [← h, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := UInt8) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ UInt8 : ProbComp UInt8) fun b => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons b)

private theorem octetWordSize : (256 : Nat) ^ 48 = 2 ^ 384 := by
  change ((2 : Nat) ^ 8) ^ 48 = 2 ^ 384
  rw [← pow_mul]

/-- Uniform octets interpreted as a full 384-bit integer. -/
def octetWord384 : List.Vector UInt8 48 ≃ Fin (2 ^ 384) :=
  (octetWordEquiv 48).trans (finCongr octetWordSize)

@[simp] theorem octetWord384_val (bytes : List.Vector UInt8 48) :
    (octetWord384 bytes).val = os2ip bytes.toList := octetWordEquiv_val 48 bytes

/-- The actual scalar-word input draws 48 octets, converts them using OS2IP
and reduces the resulting natural number modulo the scalar order. -/
def octetResidue (r : Nat) [NeZero r] : ProbComp (Fin r) :=
  (fun bytes : List UInt8 => ⟨os2ip bytes % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩) <$>
    OracleComp.replicate 48 ($ᵗ UInt8)

/-- The 48-octet sampler implements the exact word-residue distribution. -/
theorem octetResidue_law (r : Nat) [NeZero r] :
    octetResidue r =ᵈ (wordResidue <$> ($ᵗ Fin (2 ^ 384))) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective octetWord384.bijective
  have law := h.map (wordResidue (r := r))
  have he (bytes : List.Vector UInt8 48) : wordResidue (r := r) (octetWord384 bytes) =
      ⟨os2ip bytes.toList % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩ := by
    apply Fin.ext
    exact congrArg (· % r) (octetWord384_val bytes)
  unfold octetResidue
  refine ((uniformOctets_toList 48).map (fun bytes =>
    (⟨os2ip bytes % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩ : Fin r))).symm.trans ?_
  simpa only [Functor.map_map, Function.comp_def, he] using law

/-- Mathlib's canonical finite residue equivalence sends a residue to its natural cast. -/
@[simp] theorem finEquiv_zmod_cast (r : Nat) [NeZero r] (a : Fin r) :
    ZMod.finEquiv r a = (a.val : ZMod r) := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (r + 1) a)).symm

/-- The sampled scalar is the natural cast of OS2IP into the modular field. -/
def octetScalar (r : Nat) : ProbComp (ZMod r) :=
  (fun bytes => (os2ip bytes : ZMod r)) <$> OracleComp.replicate 48 ($ᵗ UInt8)

/-- The scalar holder's residue codec is literally the byte-based natural cast, with no
choice of field enumeration. -/
theorem octetScalar_eq (r : Nat) [NeZero r] :
    octetScalar r = (ZMod.finEquiv r).toEquiv <$> octetResidue r := by
  simp only [octetScalar, octetResidue, Functor.map_map]
  apply congrArg (fun f => f <$> OracleComp.replicate 48 ($ᵗ UInt8))
  funext bytes
  change (os2ip bytes : ZMod r) = ZMod.finEquiv r ⟨os2ip bytes % r, _⟩
  rw [finEquiv_zmod_cast, ZMod.natCast_mod]

private theorem replicate_draw_congr {A : Type} {a b : ProbComp A} (h : a =ᵈ b) (count : Nat) :
    OracleComp.replicate count a =ᵈ OracleComp.replicate count b := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [OracleComp.replicate_succ_bind]
    exact EvalDistEq.bind h (fun x => ih.bind_left (fun xs => pure (x :: xs)))

section Holder

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : Nat} [DecidableEq G] [SampleableType F] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n
local notation "Prog" => OracleObservation.Program H F

/-- The actual octet sampler and the abstract 384-bit sampler have the same continuation
law, jointly with the full oracle cache. -/
theorem octetHolder_run_eq {A : Type} (P : Parameters F G G₂ u n) (cred : Cred)
    {r : Nat} [NeZero r] (codec : Fin r ≃ F) (early : Bool) (k : Option Out → Prog A) (σ : Cache H F) :
    (simulateQ roImpl (wordHolder early P cred codec (octetResidue r) >>= k)).run σ =ᵈ
    (simulateQ roImpl (wordHolder early P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))) >>= k)).run σ := by
  simp only [wordHolder, bind_assoc, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left]
  exact (replicate_draw_congr (octetResidue_law r) (scalarBudget u n)).bind_left _

/-- The law applies inside any adaptive public continuation. -/
theorem octetHolder_equiv (P : Parameters F G G₂ u n) (cred : Cred)
    {r : Nat} [NeZero r] (codec : Fin r ≃ F) (early : Bool) :
    OracleObservation.Equivalent (wordHolder early P cred codec (octetResidue r))
      (wordHolder early P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))) := by
  intro k σ
  exact (octetHolder_run_eq P cred codec early k σ).map Prod.fst

variable [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

/-- Each real presentation samples its own octets, including after honest issuance. -/
noncomputable def octetZKReal (P : Parameters F G G₂ u n) {r : Nat} [NeZero r] (codec : Fin r ≃ F)
    {D : Type} (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop)
    (A : ZKAdv H F G₂ Unit D Out) : ProbComp Bool :=
  keyGen >>= fun key => observeHolder (issuedOffer P issue adm key)
    (fun cred => wordHolder true P cred codec (octetResidue r)) (A.run P.core.pk) (fun _ => none)

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
/-- Honest-issuance observers cannot distinguish how the identical residue law was sampled. -/
theorem octetZKReal_law (P : Parameters F G G₂ u n) {r : Nat} [NeZero r] (codec : Fin r ≃ F)
    {D : Type} (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop)
    (A : ZKAdv H F G₂ Unit D Out) :
    octetZKReal P codec keyGen issue adm A =ᵈ wordZKReal P codec keyGen issue adm A := by
  unfold octetZKReal wordZKReal
  apply EvalDistEq.bind_right
  intro key
  let offer := issuedOffer P issue adm key
  let left := fun cred => wordHolder true P cred codec (octetResidue r)
  let right := fun cred => wordHolder true P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))
  have he := OracleObservation.simulate (withHolder (provided offer left))
      (withHolder (provided offer right)) (fun t => ?_) (A.run P.core.pk)
  · simpa only [observeHolder, bind_pure] using he pure (fun _ => none)
  · rcases t with _ | q
    · exact fun _ _ => EvalDistEq.rfl
    · unfold withHolder provided
      refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun oc => ?_
      cases oc with
      | none => exact fun _ _ => EvalDistEq.rfl
      | some cred => exact octetHolder_equiv P cred codec true

/-- The BBS/date zero-knowledge bound for the holder using real 48-octet draws. -/
theorem octetHolder_zeroKnowledge [SampleableType G] (P : Parameters F G G₂ u n)
    {r : Nat} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    {D : Type} (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop)
    (hIssue : ∀ k d, adm d → ∀ cred ∈ support (issue k d), ValidCredential P cred)
    (A : ZKAdv H F G₂ Unit D Out) (q qp : Nat)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    let Z := zkSetup P keyGen issue adm
    ENNReal.absDiff (Pr{let b ← octetZKReal P codec keyGen issue adm A}[b = true])
      (Pr{let b ← Z.zkExp A true}[b = true]) ≤
      qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹) +
      (qp * (4 * preFailure F) + qp *
        ∑ i, ((entryAt (F := F) (G := G) (G₂ := G₂) (u := u) (n := n) i).tries : ℝ≥0∞) *
          ((q + qp * 5) * predict F i)) := by
  intro Z
  rw [(octetZKReal_law P codec keyGen issue adm A).prEvent_eq (· = true)]
  exact wordHolder_zeroKnowledge P hr codec keyGen issue adm hIssue A q qp hR hP

variable [DecidableEq F]

/-- Running the holder and both live verifiers with actual octets preserves the existing
joint failure bound. -/
theorem octetHolder_verifier_failure_le (P : Parameters F G G₂ u n) (cred : Cred) (valid : ValidCredential P cred)
    {r : Nat} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) :
    Pr{let z ← ((simulateQ roImpl (checkedWords P cred codec (octetResidue r))).run (fun _ => none))}[
      z.1.2 = false] ≤ ((u + 9 : Nat) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let check := fun out => checkOutput P out >>= fun verdict => pure (out, verdict)
  have h := (octetHolder_run_eq P cred codec true check (fun _ => none)).prEvent_eq (fun z => z.1.2 = false)
  simp only [checkedWords, check] at h ⊢
  exact h.le.trans (wordHolder_verifier_failure_le P cred valid hr codec)

end Holder

section ModularField

variable {r u n : Nat} [Fact r.Prime] [NeZero r]
variable {G G₂ : Type} [AddCommGroup G] [Module (ZMod r) G] [AddCommGroup G₂] [Module (ZMod r) G₂]
variable [DecidableEq G] [SampleableType (Nonzero (ZMod r))] [SampleableType (Nonzero G)]
variable [DecidableEq (Address (ZMod r) G G₂ u n)]

/-- The field instantiated directly as `ZMod r` uses OS2IP cast modulo `r` for every
random scalar. Its honest two-entry verification bound is stated in terms of `r`. -/
theorem octetZModHolder_verifier_failure_le (P : Parameters (ZMod r) G G₂ u n)
    (cred : Credential (ZMod r) G u n) (valid : ValidCredential P cred) (hr : r ≤ 2 ^ 256) :
    Pr{let z ← ((simulateQ roImpl (checkedWords P cred (ZMod.finEquiv r).toEquiv (octetResidue r))).run
      (fun _ => none))}[z.1.2 = false] ≤ ((u + 9 : Nat) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ +
        scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  simpa only [Nat.card_zmod] using octetHolder_verifier_failure_le P cred valid hr (ZMod.finEquiv r).toEquiv

end ModularField

end Socket.BbsDate.Profile
