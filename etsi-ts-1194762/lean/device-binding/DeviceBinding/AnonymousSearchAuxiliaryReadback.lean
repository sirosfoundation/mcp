-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAuxiliary
import DeviceBinding.AnonymousProducerPair

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {A R : Type} {limbs reps bits T U V : Nat}

section Outcomes
variable (rounds : R → SMRound) (fits : bits ≤ 256) (indexFits : limbs*reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (P : OracleComp RawSHA A)
variable (score : A → Bool) (root : A → BindingDigest) (payload : A → ByteArray)
variable (s : SeedTable) (w : World limbs reps) (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest)

theorem returnedTransfer (j : Fin limbs) (word : TransferBlock reps) (sibling : A)
    (found : (partnersAt rounds fits outside P score root payload s w xs ys).transfer j = some (word,sibling)) :
    let F := worldFamily outside P s
    let d := root (F w)
    firstPassing (transferTest fits F score root w j) xs.1 = some word ∧
      sibling = F (transferWorld w d j word) := by
  intro F d
  change (firstPassing (transferTest fits F score root w j) xs.1).map _ = some (word,sibling) at found
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  exact ⟨hv,rfl⟩

theorem returnedField (i : Option R) (word : BindingDigest) (sibling : A)
    (found : (partnersAt rounds fits outside P score root payload s w xs ys).field i = some (word,sibling)) :
    let rem := bbsOutside outside s
    let F := worldFamily outside P s
    let d := root (F w)
    firstPassing (roleTest rem F score root w (i.map rounds)) xs.2 = some word ∧
      sibling = F (fieldWorld rem w d (i.map rounds) word) := by
  intro rem F d
  change (firstPassing (fieldTest rem rounds F score root w i) xs.2).map _ = some (word,sibling) at found
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  cases i <;> exact ⟨hv,rfl⟩

include indexFits in
/-- The selected transfer word returns a scored sibling at the same digest
and changes the actual leading-bit challenge for at least one requested
repetition of this particular limb. -/
theorem transferReadback (p : Profile) (shake : ByteArray → Prefix128) (j : Fin limbs)
    (word : TransferBlock reps) (sibling : A)
    (found : (partnersAt rounds fits outside P score root payload s w xs ys).transfer j = some (word,sibling)) :
    let F := worldFamily outside P s
    let d := root (F w)
    let rem := bbsOutside outside s
    let changed := transferWorld w d j word
    score sibling = true ∧ root sibling = d ∧ ∃ t,
      (projectedWords (reps := reps) p bits fits (sha rem w) shake d).transfer j t ≠
      (projectedWords (reps := reps) p bits fits (sha rem changed) shake (root sibling)).transfer j t := by
  intro F d rem changed
  obtain ⟨picked,rfl⟩ := returnedTransfer rounds fits outside P score root payload s w xs ys j word sibling found
  exact transfer_partner_witness p fits indexFits rem shake F score root w j xs.1 word picked

include indexFits in
/-- The first passing field sibling changes the actual reduced challenge
after reevaluating XMD’s dependent second block. A changed root at the same
first-block site exhibits a concrete B0 collision in the original SHA table. -/
theorem fieldReadback (i : Option R) (word : BindingDigest) (sibling : A)
    (found : (partnersAt rounds fits outside P score root payload s w xs ys).field i = some (word,sibling)) :
    let F := worldFamily outside P s
    let d := root (F w)
    let rem := bbsOutside outside s
    let r := i.map rounds
    let changed := fieldWorld rem w d r word
    let table := sha rem w
    score sibling = true ∧
      derivedField (sha rem changed) r (root sibling) ≠ derivedField table r d ∧
      (d = root sibling ∨ collideAt table (b0Key (roleInput r d) (roleDST r))
        (b0Key (roleInput r (root sibling)) (roleDST r))) := by
  intro F d rem r changed table
  obtain ⟨hit,rfl⟩ := returnedField rounds fits outside P score root payload s w xs ys i word sibling found
  have passed := role_partner_witness indexFits rem F score root w r xs.2 word hit
  have site := role_partner_site indexFits rem F score root w r xs.2 word hit
  have move := fill_at_address indexFits rem w r (roleInput r d) word
  change sha rem changed = Function.update table (firstAddress table (roleInput r d) (roleDST r)) word at move
  change firstAddress table (roleInput r d) (roleDST r) =
    firstAddress (sha rem changed) (roleInput r (root (F changed))) (roleDST r) at site
  rw [move] at site
  exact ⟨passed.1,passed.2.2,same_site_root_or_collision table r d (root (F changed)) word site⟩

end Outcomes
section Parsed
open AcceptedTranscript
variable {L coreCount : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps

private def rawVerifier (shake : ByteArray → Prefix128) : QueryImpl VerifierReads (OracleComp RawSHA)
  | .inl msg => RawSHA.query msg
  | .inr msg => pure (shake msg)

private theorem rawVerifier_exact (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    runAt (simulateQ (rawVerifier shake) P) sha = evalVerifierReads sha shake P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q with
    | inl k => simpa [runAt,rawVerifier,evalVerifierReads] using ih (sha k)
    | inr k => simpa [runAt,rawVerifier,evalVerifierReads] using ih (shake k)

/-- Each pass sends the wire actually emitted by the prover through the same
source, registered per-wire parser and registered verifier reads. SHAKE
and the nonce are fixed; the public SHA remains open throughout this program. -/
noncomputable def registeredRaw (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (shake : ByteArray → Prefix128) (wallet : OracleComp RawSHA ByteArray) : OracleComp RawSHA (Option Obs) := do
  let wire ← wallet
  simulateQ (rawVerifier shake) (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)

theorem registeredRaw_read (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (wallet : OracleComp RawSHA ByteArray) :
    runAt (registeredRaw base I v parsed req source p pk nonce shake wallet) sha =
      evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce (runAt wallet sha)) := by
  simp only [registeredRaw, runAt, simulateQ_bind]
  exact rawVerifier_exact sha shake _

theorem registeredRaw_exact (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (wallet : OracleComp RawSHA ByteArray)
    (o : Obs) (hit : runAt (registeredRaw base I v parsed req source p pk nonce shake wallet) sha = some o) :
    o = fixedObservation (profile := p) base.pedersen v sha shake parsed o.output := by
  let wire := runAt wallet sha
  have observed : evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce wire) = some o := by
    have reduce : runAt (registeredRaw base I v parsed req source p pk nonce shake wallet) sha =
        evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce wire) := by
      simp only [registeredRaw, runAt, simulateQ_bind]
      exact rawVerifier_exact sha shake
        (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
    exact reduce.symm.trans hit
  have bindEval {X Y : Type} (P : OracleComp VerifierReads X) (next : X → OracleComp VerifierReads Y) :
      evalVerifierReads sha shake (P >>= next) = evalVerifierReads sha shake (next (evalVerifierReads sha shake P)) := by
    simp only [evalVerifierReads, simulateQ_bind]
    rfl
  unfold MultiUser.parsedReadback at observed
  rw [bindEval] at observed
  cases h : evalVerifierReads sha shake (source p pk nonce wire) with
  | none => rw [h] at observed; cases observed
  | some envelope =>
    rw [h] at observed
    dsimp only at observed
    cases pick : readRegisteredBbsEphOutput base (req p pk nonce) envelope wire with
    | none => rw [pick] at observed; cases observed
    | some sel =>
      obtain ⟨registration, value⟩ := sel
      rw [pick] at observed
      simp only [registeredVerifierReads_eval, Option.some.injEq] at observed
      rw [← observed]
      rfl

theorem registeredRaw_words (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (wallet : OracleComp RawSHA ByteArray)
    (fits : base.transfer.bc ≤ 256) (o : Obs)
    (hit : runAt (registeredRaw base I v parsed req source p pk nonce shake wallet) sha = some o) :
    o.binding = selectedRoot base.pedersen v sha parsed o.output ∧
      observationWords p (fits.trans (by decide)) o =
        projectedWords (limbs := limbs) (reps := base.transfer.reps) p base.transfer.bc fits sha shake o.binding := by
  have exactObs := registeredRaw_exact base I v parsed req source p pk nonce sha shake wallet o hit
  constructor
  · exact congrArg InnerDigestNative.Observation.binding exactObs
  · conv_lhs => rw [exactObs]
    rw [show o.binding = (fixedObservation (profile := p) base.pedersen v sha shake parsed o.output).binding from
      congrArg InnerDigestNative.Observation.binding exactObs]
    rfl

end Parsed
end DeviceBinding.AnonymousEnrollment.Search
