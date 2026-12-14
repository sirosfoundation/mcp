-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerStagedSearch
import AnonymousIssuerPrefixLaw

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary ENNReal
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L limbs N honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (root : BbsEphRequest limbs N L)
variable (select : Parameters → Session L limbs N honest controlled Nonce State)
    (p : Profile) (S T U V : Nat)

local notation "Rows(" b ")" => Staged.rowsProgram (Session.spec b) (Session.I b) (Session.v b)
  (Session.parsed b) (Session.req b) (Session.source b) (Session.schema b) (Session.choose b)
  (Session.pre b) (Session.wallet b) (Session.encode b)
local notation "Probe(" b ")" => Staged.fieldProbe (Session.spec b) (Session.I b) (Session.v b)
  (Session.parsed b) (Session.req b) (Session.source b) (Session.schema b) (Session.choose b)
  (Session.pre b) (Session.wallet b) (Session.encode b)

/-- Though the choice of the whole client is adaptive, its field
comparison probe has one budget on the initial empty table. This is
where collisions with the setup cells are charged. -/
private theorem charge {A B : Type} (setup : OracleComp Raw A) (probe : A → OracleComp Raw Bool)
    (cost : Nat) (budget : IsQueryBoundP (setup >>= probe) rawShaQuery cost)
    (detect : ∀ a initial z, z ∈ support (runPublic (probe a) initial) → z.1 = true →
      RepresentativeCacheCollision z.2)
    (f : A × Cache → ProbComp B) (bad : B → Prop) (loss : ENNReal)
    (after : ∀ a ∈ support (runPublic setup (fun _ => none)),
      Pr{let y ← f a}[bad y] ≤ loss +
        Pr{let flag ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (probe a.1) a.2}[flag = true]) :
    Pr{let y ← runPublic setup (fun _ => none) >>= f}[bad y] ≤ loss +
      ((cost * (cost - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  let draw := runPublic setup (fun _ => none)
  have col := ordinarySha_representative_birthday (setup >>= probe) cost
    (distinctShaBudget_of_rawCount _ _ budget ∅)
  rw [rawRun_bind] at col
  have observed : Pr{let z ← (draw >>= fun a => runPublic (probe a.1) a.2)}[z.1 = true] ≤
      ((cost * (cost - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
    refine (prEvent_mono_of_support _ _ _ (fun z hz hit => ?_)).trans col
    rw [mem_support_bind_iff] at hz
    obtain ⟨a,_,seen⟩ := hz
    exact detect _ _ z seen hit
  refine le_trans ?_ (add_le_add le_rfl observed)
  have each (a) (ha : a ∈ support draw) :
      Pr{let z ← f a}[bad z] ≤ loss + Pr{let z ← runPublic (probe a.1) a.2}[z.1 = true] := by
    have result := after a ha
    rw [show Signing.Table.run (fun _ => $ᵗ BindingDigest) (probe a.1) a.2 =
      Prod.fst <$> runPublic (probe a.1) a.2 from rfl, prEvent_map] at result
    exact result
  let _ : MeasurableSpace (A × Cache) := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete]
  refine (MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support draw each)).trans ?_
  rw [MeasureTheory.lintegral_add_left measurable_const,MeasureTheory.lintegral_const]
  exact add_le_add (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) le_rfl

section Session
variable (b : Session L limbs N honest controlled Nonce State)
    (keys : Fin honest → EnrollmentSecret) (initial : Cache)

local notation "Client" => Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (MultiUser.run keys (play b p S T U V (honestPublicKey ∘ keys)) (fun _ => [])) initial
local notation "Draw" => Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (Rows(b) keys (fun _ => []) p S T U V) initial

private theorem oldest (e : RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled)
    (hist : Logs honest) (reached : (some e,hist) ∈ support Client) :
    ∃ o, e.rows.getLast? = some o ∧ o.1.original.accepted = e.original.accepted := by
  unfold play registeredReplayClient at reached
  simp only [MultiUser.run,Signing.Table.run,simulateQ_bind,StateT.run_bind,map_bind,mem_support_bind_iff] at reached
  obtain ⟨stage,_,h⟩ := reached
  rcases stage with ⟨⟨⟨_ | ⟨ctx,n,reads⟩,sh⟩,past⟩,cache⟩
  · simp [simulateQ_pure,StateT.run_pure] at h
  · simp only [simulateQ_bind,StateT.run_bind,map_bind,mem_support_bind_iff] at h
    obtain ⟨_,_,result,_,h⟩ := h
    simp only [simulateQ_pure,StateT.run_pure,map_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    exact registeredEvidence_oldestAccepted b.spec b.I b.schema p ctx n reads _ e h.1.symm

private theorem project_missing
    (admission : ∀ rows ∈ support Draw, ∀ o, rows.getLast? = some o → o.1.original.accepted.isSome →
      ∃ c v, rowCenter b.spec o = some c ∧ o.1.parsed = some v ∧ b.check v = true) :
    Pr{let z ← Client}[∃ e, z.1 = some e ∧ e.original.Accepts ∧
        ¬completePartners b.spec b.I b.schema p b.valid S T U V b.check e] ≤
      Pr{let rows ← Draw}[rowsSearchMiss b.spec p (b.valid.challengeMax.trans (by decide : 128 ≤ 256))
        b.check rows S T U V] := by
  let proj := fun z : Evidence b => (z.1.map RegisteredEvidence.rows).getD []
  have law : proj <$> Client = Draw := by
    rw [Staged.rowsProgram,← registeredReplay_rows_raw]
    simp only [proj,play,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
  rw [← law,prEvent_map]
  apply prEvent_mono_of_support
  rintro ⟨_ | e,hist⟩ seen ⟨e',eq,accepts,miss⟩
  · cases eq
  cases Option.some.inj eq
  obtain ⟨o,old,same⟩ := oldest p S T U V b keys initial e hist seen
  have rowsSeen : e.rows ∈ support Draw := by
    rw [← law,support_map]
    exact ⟨_,seen,rfl⟩
  exact (acceptedMissingPartners_iff b.spec p _ b.check S T U V e.rows
    (admission _ rowsSeen)).mp ⟨⟨o,old,same ▸ accepts⟩,miss⟩

end Session

/-- Search loss on the actual joint history, including duplicate-key
rejection and both kinds of setup overlap. The only reader obligation is
that the oldest accepting row passes the selected public centre check. -/
theorem missing_le
    (shape : ∀ t, (select t).spec.transfer = root.transfer)
    (fitI : limbs * root.transfer.reps ≤ 65536)
    (tail : Parameters → ByteArray → Option DeviceBindingTailBytes)
    (addresses : ∀ t, let b := select t
      NativeCenterAddresses b.spec b.I b.v b.parsed b.req (tail t))
    (encodeInj : ∀ t, Function.Injective (select t).encode)
    (sameNonce : ∀ t p pk n,
      ((select t).req p pk ((select t).encode n).val).nonce = ((select t).encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP ((select t).choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ t pk owners, IsQueryBoundP ((select t).pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((select t).source p pk ((select t).encode n).val wire)
      (fun _ => True) r)
    (admission : ∀ keys ∈ support (sampleHonestKeys honest), ∀ a ∈ support (setupLaw root),
      let b := select a.1.1
      ∀ rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (Rows(b) keys (fun _ => []) p S T U V) a.2),
      ∀ o, rows.getLast? = some o → o.1.original.accepted.isSome →
        ∃ c v, rowCenter b.spec o = some c ∧ o.1.parsed = some v ∧ b.check v = true)
    (ν : ENNReal) (point : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue + 4
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := 4 + ((qKeys + qIssue + registeredSearchRowsSHA root p S T U V h s r) + registeredFieldB0Extra p U)
    Pr{let z ← experiment p S T U V root select}[missing p S T U V select z] ≤
      registeredSearchSamplingLoss root p (3*h+s) (r+registeredSearchNativeReadCap root p)
        (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro qPre qOriginal Q
  rw [experiment_setup]
  apply prEvent_bind_le_of_forall_le_of_support
  intro keys hk
  let probe := fun a : Parameters × List PrefixHashRead => Probe(select a.1) keys (fun _ => []) p S T U V
  have budget : IsQueryBoundP (setupRaw root >>= probe) rawShaQuery Q := by
    have four : IsQueryBoundP (setupRaw root) rawShaQuery 4 := by
      exact IsQueryBoundP.of_imp (fun q hq => by cases q <;> simp_all only [rawShaQuery,Sum.isRight])
        (setupRaw_budget root)
    apply isQueryBoundP_bind four
    intro a _
    let b := select a.1
    have bh := Staged.probe_budget b.spec b.I b.v b.parsed b.req b.source b.schema b.choose
      b.pre b.wallet b.encode keys (fun _ => []) p S T U V qKeys qIssue h s r
      (keyBound a.1 _) (issueBound a.1) (walletBound a.1) (signBound a.1) (sourceBound a.1)
    have transfer : b.spec.transfer = root.transfer := shape a.1
    simpa only [registeredSearchRowsSHA,registeredSearchNativeReadCap,transfer] using bh
  have detect (a : Parameters × List PrefixHashRead) (initial : Cache) (z : Bool × Cache) :
      z ∈ support (runPublic (probe a) initial) → z.1 = true → RepresentativeCacheCollision z.2 :=
    let b := select a.1
    Staged.probe_collision b.spec b.I b.v b.parsed b.req b.source b.schema b.choose b.pre b.wallet
      b.encode keys (fun _ => []) p S T U V initial z
  apply charge (setupRaw root) probe Q budget detect
  intro a ha
  obtain ⟨ok,len,_⟩ := setupLaw_live root a ha
  let t := a.1.1
  let b := select t
  have transfer : b.spec.transfer = root.transfer := shape t
  have size : limbs * b.spec.transfer.reps ≤ 65536 := transfer.symm ▸ fitI
  rw [bind_pure_comp,prEvent_map]
  refine (project_missing p S T U V b keys a.2 (admission keys hk a ha)).trans ?_
  have miss := Staged.miss b.spec b.I b.v b.parsed b.req b.source b.schema b.choose b.pre b.wallet
    b.encode a.1.2 a.2 ok keys (fun _ => []) p (b.valid.challengeMax.trans (by decide : 128 ≤ 256))
    size b.check S T U V (tail t) (addresses t) (encodeInj t) (sameNonce t) pairing bp2
    qKeys qIssue h s r ht hx hb hs (keyBound t _) (issueBound t) (walletBound t)
    (signBound t) (sourceBound t) ν point
  simpa only [qPre,qOriginal,len,registeredSearchSamplingLoss,registeredSearchNativeReadCap,transfer] using miss

end
end DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
