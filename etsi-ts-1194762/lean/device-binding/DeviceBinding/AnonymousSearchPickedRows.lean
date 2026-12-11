-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedWorld
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

local notation "Row" => LayoutRow base × WalletLog honest

private theorem selectedIndex {N : Nat} {A : Type} (f : Fin N → A) (test : A → Bool) (i : Fin N) (a : A)
    (hit : (firstPassing (fun j => test (f j)) id).map (fun j => (j,f j)) = some (i,a)) :
    a = f i ∧ test a = true := by
  obtain ⟨j,pass,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,firstPassing_sound (fun j => test (f j)) id _ pass⟩

/-- Identify the selected rows themselves, not just projected values:
their full physical bytes and signing logs are exactly those read at the
returned SHAKE/BBS indices, and their native predicates really passed. -/
theorem pickedPhysicalPasses (report : Ix → Row) (c : Center) (a : Obs)
    (original : rowCenter base (report (.inl ())) = some c) (parsedOriginal : (report (.inl ())).1.parsed = some a)
    (z : PickedRows Row p limbs S T U V) :
    let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []
    pickRegistered base p fits check S T U V rows = some z →
    z.original = report (.inl ()) ∧ rows.getLast? = some z.original ∧
    (∀ i child, z.shake = some (i,child) → child = report (.inr (.inl (c.binding,i))) ∧ shakeMatch base p fits check a child.1.parsed = true) ∧
    (∀ i child, z.bbs = some (i,child) → child = report (.inr (.inr (.inr (.inr (c.bbsSeed,i))))) ∧
      bbsMatch base check c a child.1.parsed child.1.forkCenter = true) := by
  intro rows selected
  have last : rows.getLast? = some (report (.inl ())) := by
    change (evalCollect report _ _ _ _).getLast? = _
    rw [registeredHistory_of_center p report (rowCenter base) c original]
    simp
  unfold pickRegistered at selected
  simp only [last,bind,Option.bind_some,original,parsedOriginal,Option.pure_def,Option.some.injEq] at selected
  subst z
  refine ⟨rfl,last,?_,?_⟩
  · intro i child hit
    let job := fun i : Fin S => (.inr (.inl (c.binding,i)) : Ix)
    let test := fun r : Row => shakeMatch base p fits check a r.1.parsed
    have lookup := nativeTrial_exact report (rowCenter base) p c original job (memShakeChoice p c) test
    have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
      rw [choices_length]
      cases p <;> unfold passCount <;> simp only <;> omega
    dsimp only at lookup
    rw [size] at lookup
    exact selectedIndex (fun j => report (job j)) test i child (lookup.symm.trans hit)
  · intro i child hit
    let job := fun i : Fin V => (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : Ix)
    let test := fun r : Row => bbsMatch base check c a r.1.parsed r.1.forkCenter
    have lookup := nativeTrial_exact report (rowCenter base) p c original job (memBbsChoice p c) test
    have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
      rw [choices_length]
      cases p <;> unfold passCount <;> simp only <;> omega
    dsimp only at lookup
    rw [size] at lookup
    exact selectedIndex (fun j => report (job j)) test i child (lookup.symm.trans hit)

private theorem readOriginal (sha : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire : ByteArray)
    (read : Mode1Reader I.PK ByteArray BlsG1 L limbs) :
    evalVerifierReads sha sh (observationRead read p pk nonce wire) =
      ⟨wire,retainedReadAt read sha sh p pk nonce wire⟩ := by
  let ans : QueryImpl VerifierReads Id := fun
    | .inl k => pure (sha k)
    | .inr k => pure (sh k)
  change simulateQ ans (observationRead read p pk nonce wire) =
    ⟨wire,(simulateQ ans (read p pk nonce wire)).map fun v => ⟨v,sha v.target.message⟩⟩
  rw [observationRead,simulateQ_bind]
  cases h : simulateQ ans (read p pk nonce wire) <;> rfl

/-- Each observation in the genuine physical family is precisely the
registered native read at the wire *stored in its original field*. The
accepted original projection and actual first BBS seed are derived from
that same wire even if another presentation has the same output value. -/
theorem familyWires (words : Fin S → Prefix128) (tab : Key honest → Reply) (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (tables y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) →
    ∀ x j, let row := (family (x,j)).1
      let wire := row.original.wire
      let table := tables (x,j)
      let sh := (phase words j).shakeAt shake
      row.original.accepted = retainedReadAt (encodedRegisteredReader base I (fun n : ByteArray => n) req source)
        table sh p pk nonce wire ∧
      row.parsed = evalVerifierReads table sh (MultiUser.parsedReadback base req source I v parsed p pk nonce wire) ∧
      row.forkCenter = row.parsed.map fun b => ⟨b.binding,table (bbsB0Address base.pedersen v b)⟩ := by
  intro cache tables P hf
  obtain ⟨tape,law⟩ := registeredFamily_realized base I v parsed req source tables shake
    (fun y => phase words y.2) tab p pk nonce client family hf
  intro x j
  rw [law (x,j)]
  dsimp only [registeredAt]
  rw [readOriginal I p pk nonce]
  exact ⟨rfl,rfl,rfl⟩

end DeviceBinding.AnonymousEnrollment.Search
