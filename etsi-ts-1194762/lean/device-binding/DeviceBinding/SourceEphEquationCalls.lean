-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SourceEphAttachment

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

/-- The two source operands of a primitive equality test, in comparison order. -/
abbrev EphEquality (Point : Type) := Point × Point

def EphEquality.Holds {Point : Type} (eqn : EphEquality Point) : Prop := eqn.1 = eqn.2

/-- The nonidentity test and ordered primitive equalities of PAVerify. -/
structure EphPAComparisons (Tom : Type) where
  u1 : Tom
  rows : Fin 8 → EphEquality Tom

def EphPAComparisons.Holds {Tom : Type} (comp : EphPAComparisons Tom) (identity : Tom) : Prop :=
  comp.u1 ≠ identity ∧ ∀ i, (comp.rows i).Holds

/-- The three original integer range tests and two source point comparisons
of one flattened transfer row. -/
structure EphTransferComparisons (Bls Tom : Type) where
  z : Nat
  challenge : Nat
  lower : Nat
  upper : Nat
  challengeBound : Nat
  bls : EphEquality Bls
  tom : EphEquality Tom

def EphTransferComparisons.Holds {Bls Tom : Type} (comp : EphTransferComparisons Bls Tom) : Prop :=
  comp.lower ≤ comp.z ∧ comp.z < comp.upper ∧ comp.challenge < comp.challengeBound ∧
    comp.bls.Holds ∧ comp.tom.Holds

/-- A source SM comparison retains the selected opening and the PA tests.
An identity multiplication has no opening. -/
structure EphSMComparisons (Tom : Type) where
  alpha : Nat
  bit : Nat
  opening : Option (EphEquality (Tom × Tom))
  pa : EphPAComparisons Tom

def EphSMComparisons.Holds {Tom : Type} (comp : EphSMComparisons Tom) (identity : Tom) : Prop :=
  comp.alpha ≠ 0 ∧ comp.alpha < p256Order ∧ (comp.bit = 0 ∨ comp.bit = 1) ∧
    (∃ opened, comp.opening = some opened ∧ opened.Holds) ∧ comp.pa.Holds identity

/-- Primitive comparison operands taken from the four actual calls. Transfer
rows have the source loop's flat order and SM rows have its round order. -/
structure EphSourceComparisons (Bls Tom : Type) (limbs reps : Nat) where
  link : EphPAComparisons Tom
  transfer : Fin (limbs * reps) → EphTransferComparisons Bls Tom
  curve : Fin 6 → EphEquality Tom
  sm : SMRound → EphSMComparisons Tom

def EphSourceComparisons.Holds {Bls Tom : Type} {limbs reps : Nat}
    (comp : EphSourceComparisons Bls Tom limbs reps) (identity : Tom) : Prop :=
  comp.link.Holds identity ∧ (∀ i, (comp.transfer i).Holds) ∧
    (∀ i, (comp.curve i).Holds) ∧ (∀ i, (comp.sm i).Holds identity)

namespace TomLinkInterpretation

variable {Tom : Type} (tom : TomLinkInterpretation Tom)

/-- The left and right source operands of `ep-tom-challenge-check`. -/
private def challengeComparison (e : Nat) (left first target : Tom) : EphEquality Tom :=
  (left, tom.add first (tom.scale target e))

/-- `ep-pa-verify` uses these rows for both the link and nested SM calls. -/
def paComparisons (c : PACommitments Tom) (a : PAAnnouncement Tom) (e : Nat) (z : PAResponse Nat) : EphPAComparisons Tom :=
  let check := tom.challengeComparison e
  let f1 := tom.sub c.bX c.aX
  let p1 := tom.sub c.bY c.aY
  let p2 := tom.add (tom.add c.aX c.bX) c.sX
  let f3 := tom.sub c.aX c.sX
  let p3 := tom.add c.aY c.sY
  ⟨a.U1, ![check (tom.commit z.t z.rt) a.T1 a.Ct,
    check (tom.commit z.f z.rf) a.T2 f1,
    check (tom.add (tom.scale f1 z.t) (tom.scale tom.ht z.e1)) a.T3 p1,
    check (tom.add (tom.scale a.Ct z.t) (tom.scale tom.ht z.e2)) a.T4 p2,
    check (tom.commit z.g z.rg) a.T5 f3,
    check (tom.add (tom.scale a.Ct z.g) (tom.scale tom.ht z.e3)) a.T6 p3,
    check (tom.scale tom.gt z.v3) a.U3 a.U1,
    check (tom.add (tom.scale f1 z.v1) (tom.scale tom.ht z.v2)) a.U2 a.U1]⟩

/-- Interpret the source PA identity and equality results as typed checks. -/
theorem paComparisons_iff (c : PACommitments Tom) (a : PAAnnouncement Tom) (e : Nat) (z : PAResponse Nat) :
    (tom.paComparisons c a e z).Holds tom.identity ↔ tom.sourceChecks c a e z := by
  simp [EphPAComparisons.Holds, EphEquality.Holds, paComparisons, challengeComparison,
    sourceChecks, Fin.forall_fin_succ]

/-- Primitive comparisons of `ep-on-curve-verify` in wire order. -/
def curveComparisons (cq : Tom × Tom) (first : OnCurve.First Tom) (e : Nat) (z : Fin 8 → Nat) :
    Fin 6 → EphEquality Tom :=
  let check := tom.challengeComparison e
  let residual := tom.sub (tom.add (tom.sub first.ySq first.xCube) (tom.scale cq.1 3))
    (tom.scale tom.gt p256BInteger)
  ![check (tom.commit (z 0) (z 1)) (first.ann 0) cq.1,
    check (tom.commit (z 2) (z 3)) (first.ann 1) cq.2,
    check (tom.add (tom.scale cq.1 (z 0)) (tom.scale tom.ht (z 4))) (first.ann 2) first.xSq,
    check (tom.add (tom.scale first.xSq (z 0)) (tom.scale tom.ht (z 5))) (first.ann 3) first.xCube,
    check (tom.add (tom.scale cq.2 (z 2)) (tom.scale tom.ht (z 6))) (first.ann 4) first.ySq,
    check (tom.scale tom.ht (z 7)) (first.ann 5) residual]

theorem curveComparisons_iff (cq : Tom × Tom) (first : OnCurve.First Tom) (e : Nat) (z : Fin 8 → Nat) :
    (∀ i, (tom.curveComparisons cq first e z i).Holds) ↔ tom.sourceOnCurveChecks cq first e z := by
  simp [EphEquality.Holds, curveComparisons, challengeComparison, sourceOnCurveChecks, Fin.forall_fin_succ]

/-- Use the actual finite scale result in the opening, before checking the
PA invocation at its original linked and round commitments. -/
def smComparisons (scaled : P256SourceCoordinates) (linked : Tom × Tom) (first : SMFirst Tom)
    (bit e : Nat) (response : SocketSMResponse) : EphSMComparisons Tom where
  alpha := response.alpha
  bit := bit
  opening := scaled.map fun xy =>
    ((tom.commit xy.1 response.blindings.1, tom.commit xy.2 response.blindings.2), first.selected bit)
  pa := tom.paComparisons (first.paCommitments linked) first.pa e response.pa

theorem smComparisons_iff (scaled : P256SourceCoordinates) (linked : Tom × Tom) (first : SMFirst Tom)
    (bit e : Nat) (response : SocketSMResponse) :
    (tom.smComparisons scaled linked first bit e response).Holds tom.identity ↔
      tom.sourceSMChecks scaled linked first bit e response := by
  cases scaled <;> simp [EphSMComparisons.Holds, EphEquality.Holds, smComparisons, sourceSMChecks, paComparisons_iff]

end TomLinkInterpretation

namespace BlsTransferInterpretation

variable {Bls Tom : Type} (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)

/-- The ACL2 transfer compares these source group operands, with the original
integer `z`, challenge and registered commitment generator pair. -/
def transferComparisons (cfg : TransferConfig) (Y0 Y1 : Bls)
    (statement : TransferStatement Bls Tom) (response : SocketTransferResponse) : EphTransferComparisons Bls Tom where
  z := response.z
  challenge := response.c
  lower := cfg.lower
  upper := cfg.upper
  challengeBound := cfg.challengeBound
  bls := (bls.add (bls.mul Y0 response.z) (bls.mul Y1 response.s1),
    bls.add statement.K1 (bls.mul statement.D response.c))
  tom := (tom.commit response.z response.s2, tom.add statement.K2 (tom.scale statement.T response.c))

theorem transferComparisons_iff (cfg : TransferConfig) (Y0 Y1 : Bls)
    (statement : TransferStatement Bls Tom) (response : SocketTransferResponse) :
    (bls.transferComparisons tom cfg Y0 Y1 statement response).Holds ↔
      bls.sourceChecks tom cfg Y0 Y1 statement response := Iff.rfl

end BlsTransferInterpretation

variable {Bls Tom : Type} {limbs coreCount L : Nat}
variable {r : BbsEphRequest limbs coreCount L}

/-- The expected table is assembled at the prepared source tuple with its
actual commitment generators, original width and original public replies. No
output from a native verifier enters these computations. -/
def SourceEphPrepared.comparisons (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom) : EphSourceComparisons Bls Tom limbs r.transfer.reps where
  link := let l := source.linkInputs
    tom.paComparisons (tom.linkStatement r.transfer.bx l.tomCommitments l.hPoint l.linkedPoint)
      l.announcement l.challenge l.response
  transfer k := let t := source.transferInputs (r := r)
    let (j,i) := (finProdFinEquiv (m := limbs) (n := r.transfer.reps)).symm k
    bls.transferComparisons tom t.cfg t.y0 t.y1 (t.statement j i) (t.response k)
  curve := let c := source.curveInputs
    tom.curveComparisons (tom.foldCommitments r.transfer.bx c.tomCommitments) c.first c.challenge c.response
  sm i := let s := source.smInputs
    tom.smComparisons (source.smScale i) s.linkedPoint (s.first i) (s.bit i) (s.challenge i) (s.response i)

/-- The primitive comparison results of the actual source calls imply the
four typed source checks, when their interpreted operands are the table of
this exact tuple. The public guards are checked at preparation. -/
theorem SourceEphPrepared.checks_of_comparisons (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (actual : EphSourceComparisons Bls Tom limbs r.transfer.reps)
    (sameOperands : actual = source.comparisons (r := r) bls tom)
    (outcomes : actual.Holds tom.identity)
    (guards : SocketDevicePublicGuards r.transfer limbs source.representative source.sigR) :
    source.Checks (r := r) bls tom := by
  subst actual
  obtain ⟨link, transfer, curve, sm⟩ := outcomes
  refine ⟨guards, (tom.paComparisons_iff _ _ _ _).mp link, (tom.curveComparisons_iff _ _ _ _).mp curve,
    ?_, fun i => (tom.smComparisons_iff _ _ _ _ _ _).mp (sm i)⟩
  intro j i
  have atRow := transfer (finProdFinEquiv (j,i))
  simp only [SourceEphPrepared.comparisons, Equiv.symm_apply_apply] at atRow
  exact (bls.transferComparisons_iff tom _ _ _ _ _).mp atRow

section ComparisonInterpretation

private def EphEquality.map {A B : Type} (f : A → B) (comp : EphEquality A) : EphEquality B :=
  (f comp.1, f comp.2)

private theorem EphEquality.map_holds {A B : Type} (f : A → B) {comp : EphEquality A} (h : comp.Holds) :
    (comp.map f).Holds := congrArg f h

private def EphPAComparisons.map {A B : Type} (f : A → B) (comp : EphPAComparisons A) : EphPAComparisons B :=
  ⟨f comp.u1, fun i => (comp.rows i).map f⟩

private theorem EphPAComparisons.map_holds {A B : Type} (f : A → B) {a : A} {b : B}
    (identity : ∀ x, f x = b → x = a) {comp : EphPAComparisons A} (h : comp.Holds a) :
    (comp.map f).Holds b :=
  ⟨fun hz => h.1 (identity _ hz), fun i => EphEquality.map_holds f (h.2 i)⟩

private def EphTransferComparisons.map {A B C D : Type} (f : A → C) (g : B → D)
    (comp : EphTransferComparisons A B) : EphTransferComparisons C D :=
  ⟨comp.z, comp.challenge, comp.lower, comp.upper, comp.challengeBound, comp.bls.map f, comp.tom.map g⟩

private theorem EphTransferComparisons.map_holds {A B C D : Type} (f : A → C) (g : B → D)
    {comp : EphTransferComparisons A B} (h : comp.Holds) : (comp.map f g).Holds := by
  obtain ⟨low, high, bound, bls, tom⟩ := h
  exact ⟨low, high, bound, EphEquality.map_holds f bls, EphEquality.map_holds g tom⟩

private def EphSMComparisons.map {A B : Type} (f : A → B) (comp : EphSMComparisons A) : EphSMComparisons B :=
  ⟨comp.alpha, comp.bit, comp.opening.map (EphEquality.map (Prod.map f f)), comp.pa.map f⟩

private theorem EphSMComparisons.map_holds {A B : Type} (f : A → B) {a : A} {b : B}
    (identity : ∀ x, f x = b → x = a) {comp : EphSMComparisons A} (h : comp.Holds a) :
    (comp.map f).Holds b := by
  obtain ⟨nonzero, bound, bit, ⟨opening, finite, equal⟩, pa⟩ := h
  refine ⟨nonzero, bound, bit, ⟨opening.map (Prod.map f f), ?_, EphEquality.map_holds _ equal⟩,
    EphPAComparisons.map_holds f identity pa⟩
  rw [EphSMComparisons.map, finite, Option.map_some]

/-- Interpret the source point values of each comparison. The integer tests,
row order and presence of an SM opening are retained verbatim. -/
def EphSourceComparisons.map {A B C D : Type} {limbs reps : Nat} (f : A → C) (g : B → D)
    (comp : EphSourceComparisons A B limbs reps) : EphSourceComparisons C D limbs reps where
  link := comp.link.map g
  transfer i := (comp.transfer i).map f g
  curve i := (comp.curve i).map g
  sm i := (comp.sm i).map g

/-- Transport the results of the recorded comparisons. The point map needs
only to reflect the Tom identity used in the U1 test. -/
theorem EphSourceComparisons.map_holds {A B C D : Type} {limbs reps : Nat} (f : A → C) (g : B → D)
    {a : B} {b : D} (identity : ∀ x, g x = b → x = a)
    {comp : EphSourceComparisons A B limbs reps} (h : comp.Holds a) : (comp.map f g).Holds b := by
  obtain ⟨link, transfer, curve, sm⟩ := h
  exact ⟨EphPAComparisons.map_holds g identity link, fun i => EphTransferComparisons.map_holds f g (transfer i),
    fun i => EphEquality.map_holds g (curve i), fun i => EphSMComparisons.map_holds g identity (sm i)⟩

/-- Memberwise agreement of the interpreted comparison operands. The equality
results are transported from the source values independently of this relation. -/
structure EphSourceComparisons.Agrees {Bls Tom : Type} {limbs reps : Nat}
    (actual expected : EphSourceComparisons Bls Tom limbs reps) : Prop where
  linkU1 : actual.link.u1 = expected.link.u1
  linkRows : ∀ i, actual.link.rows i = expected.link.rows i
  transferIntegers : ∀ i,
    let a := actual.transfer i
    let b := expected.transfer i
    a.z = b.z ∧ a.challenge = b.challenge ∧ a.lower = b.lower ∧ a.upper = b.upper ∧ a.challengeBound = b.challengeBound
  transferBls : ∀ i, (actual.transfer i).bls = (expected.transfer i).bls
  transferTom : ∀ i, (actual.transfer i).tom = (expected.transfer i).tom
  curve : ∀ i, actual.curve i = expected.curve i
  smAlpha : ∀ i, (actual.sm i).alpha = (expected.sm i).alpha
  smBit : ∀ i, (actual.sm i).bit = (expected.sm i).bit
  smOpening : ∀ i, (actual.sm i).opening = (expected.sm i).opening
  smU1 : ∀ i, (actual.sm i).pa.u1 = (expected.sm i).pa.u1
  smRows : ∀ i j, (actual.sm i).pa.rows j = (expected.sm i).pa.rows j

private theorem EphPAComparisons.eq_of_rows {Tom : Type} {a b : EphPAComparisons Tom}
    (identity : a.u1 = b.u1) (rows : ∀ i, a.rows i = b.rows i) : a = b := by
  cases a; cases b
  simp only [EphPAComparisons.mk.injEq]
  exact ⟨identity, funext rows⟩

/-- The expected table and the interpreted source rows agree on both sides
of every comparison and on the complete fixed set of guard operands. -/
theorem EphSourceComparisons.Agrees.eq {Bls Tom : Type} {limbs reps : Nat}
    {a b : EphSourceComparisons Bls Tom limbs reps} (h : a.Agrees b) : a = b := by
  have link := EphPAComparisons.eq_of_rows h.linkU1 h.linkRows
  have transfer : a.transfer = b.transfer := by
    funext i
    have integers := h.transferIntegers i
    have bls := h.transferBls i
    have tom := h.transferTom i
    generalize a.transfer i = x at integers bls tom ⊢
    generalize b.transfer i = y at integers bls tom ⊢
    cases x; cases y
    simp only [EphTransferComparisons.mk.injEq]
    exact ⟨integers.1, integers.2.1, integers.2.2.1,
      integers.2.2.2.1, integers.2.2.2.2, bls, tom⟩
  have curve := funext h.curve
  have sm : a.sm = b.sm := by
    funext i
    have alpha := h.smAlpha i
    have bit := h.smBit i
    have opening := h.smOpening i
    have pa := EphPAComparisons.eq_of_rows (h.smU1 i) (h.smRows i)
    generalize a.sm i = x at alpha bit opening pa ⊢
    generalize b.sm i = y at alpha bit opening pa ⊢
    cases x; cases y
    simp only [EphSMComparisons.mk.injEq]
    exact ⟨alpha, bit, opening, pa⟩
  cases a; cases b
  simp only [EphSourceComparisons.mk.injEq]
  exact ⟨link, transfer, curve, sm⟩

/-- Build the typed checks from the recorded ACL2 comparison rows. The only
proofs about outcomes are the comparisons on those raw operands. -/
theorem SourceEphPrepared.checks_of_mapped_comparisons {RawBls RawTom : Type}
    (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (actual : EphSourceComparisons RawBls RawTom limbs r.transfer.reps)
    (sourceIdentity : RawTom) (readBls : RawBls → Bls) (readTom : RawTom → Tom)
    (identity : ∀ x, readTom x = tom.identity → x = sourceIdentity)
    (members : (actual.map readBls readTom).Agrees (source.comparisons (r := r) bls tom))
    (outcomes : actual.Holds sourceIdentity)
    (guards : SocketDevicePublicGuards r.transfer limbs source.representative source.sigR) :
    source.Checks (r := r) bls tom :=
  source.checks_of_comparisons bls tom (actual.map readBls readTom) members.eq
    (EphSourceComparisons.map_holds readBls readTom identity outcomes) guards

end ComparisonInterpretation

/-- Bounds of the two source residues follow from the observed SHA word and
canonical nonce x. The original request supplies the remaining config guards. -/
theorem SourceEphPrepared.guards_of_publicOrigin {profile : Profile}
    (source : SourceEphPrepared Bls Tom limbs r.transfer.reps) (inner : BindingDigest)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (observed : source.PublicOrigin inner answer)
    (allowed : r.transfer.bx = 64 ∨ r.transfer.bx = 96 ∨ r.transfer.bx = 128)
    (valid : r.transfer.Valid)
    (count : limbs = 2 * ((256 + r.transfer.bx - 1) / r.transfer.bx))
    (representative : source.representative ≠ 0) (nonceX : source.sigR ≠ 0) :
    SocketDevicePublicGuards r.transfer limbs source.representative source.sigR := by
  refine ⟨allowed, valid, count, Nat.pos_of_ne_zero representative, ?_, Nat.pos_of_ne_zero nonceX, ?_⟩
  · rw [observed.representative, observed.innerSha]
    exact Nat.mod_lt _ p256Order_prime.pos
  · rw [observed.sigR]
    exact Nat.mod_lt _ p256Order_prime.pos

end DeviceBinding.AcceptedTranscript
