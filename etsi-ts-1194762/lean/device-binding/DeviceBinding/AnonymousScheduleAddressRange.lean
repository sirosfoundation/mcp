-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalClientRange
import DeviceBinding.AnonymousRegisteredExperiment

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
open scoped Classical
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {honest limbs reps S T U V : Nat} {A : Type}

private theorem limitState {ι κ St B : Type} {X : OracleSpec ι} {Y : OracleSpec κ}
    (P : OracleComp X B) (step : QueryImpl X (StateT St (OracleComp Y)))
    (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (bound : IsQueryBoundP P p 0) (safe : ∀ a s, ¬p a → IsQueryBoundP ((step a).run s) q 0)
    (initial : St) : IsQueryBoundP ((simulateQ step P).run initial) q 0 := by
  induction P using OracleComp.inductionOn generalizing initial with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind a cont ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    exact isQueryBoundP_bind (n := 0) (m := 0) (safe a initial (bound.1.resolve_right (by omega)))
      (fun z _ => ih z.1 (by simpa only [Nat.zero_sub,ite_self] using bound.2 z.1) z.2)

def reqOutside (ok : ByteArray → Prop) : (Requests honest).Domain → Prop
  | .inl (.inl _) => False
  | .inl (.inr req) => ¬ ok req.physical
  | .inr msg => ¬ ok msg

def portOutside (ok : ByteArray → Prop) : (Ports honest).Domain → Prop
  | .inl (.inl _) => False
  | .inl (.inr (_,msg)) => ¬ ok msg
  | .inr msg => ¬ ok msg

private theorem anyWalletRoute (ok : ByteArray → Prop) (route : ByteArray → ByteArray)
    (good : ∀ m, ok (route m)) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    IsQueryBoundP (addressRun route P st) (reqOutside ok) 0 := by
  apply limitState P _ (fun _ => False) _
  · induction P using OracleComp.inductionOn with
    | pure _ => exact isQueryBoundP_pure _ _ _
    | query_bind _ _ ih => rw [isQueryBoundP_query_bind_iff]; simp [ih]
  · rintro ((n | ⟨i,m⟩) | m) state _
    · simp [addressStep,StateT.run_lift,reqOutside]
    · simp [addressStep,StateT.run,reqOutside,isQueryBoundP_query_iff,good]
    · simp [addressStep,StateT.run_lift,reqOutside,good]

private theorem forward_range (ok : ByteArray → Prop) (P : OracleComp (Requests honest) A)
    (cache : Cache honest) (bound : IsQueryBoundP P (reqOutside ok) 0) :
    IsQueryBoundP (compiled P cache) (portOutside ok) 0 := by
  apply limitState P _ _ _ bound
  rintro ((n | req) | m) c safe
  · simp [forward,StateT.run_lift,portOutside]
  · have allowed : ok req.physical := Classical.byContradiction safe
    simp only [forward,StateT.run,isQueryBoundP_query_bind_iff]
    simp only [portOutside,allowed,not_true_eq_false,not_false_eq_true, true_or,ite_false,true_and]
    intro dig
    cases c (req.key dig) <;> simp [portOutside,allowed]
  · have allowed : ok m := Classical.byContradiction safe
    simp [forward,StateT.run_lift,portOutside,allowed]

private abbrev allowedByte (reps T U V : Nat) := Set.range (basePoolEmbedding reps T U V)

private theorem baseAllowed (m : ByteArray) : replayAddress 0 m ∈ allowedByte reps T U V := ⟨.inl m,rfl⟩

private theorem transferAllowed (r : Fin T) (root : BindingDigest) (j : Fin limbs) (m : ByteArray) :
    transferPoolRoute (reps := reps) r.val root j m ∈ allowedByte reps T U V := by
  unfold transferPoolRoute
  split
  · rename_i e i t _
    split
    · exact ⟨.inr (.inl (r,t)),rfl⟩
    · exact baseAllowed m
  · exact baseAllowed m

private theorem scalarAllowed (which i : Nat) (hit : poolKey which i 0 ∈ allowedByte reps T U V)
    (site m : ByteArray) : scalarPoolRoute which i site m ∈ allowedByte reps T U V := by
  unfold scalarPoolRoute
  split
  · exact hit
  · exact baseAllowed m

private theorem phaseAddressClean (words : Fin S → Prefix128) (q : PhaseIndex limbs S T U V) :
    IsQueryBoundP ((phase words q).address (honest := honest) reps) (reqOutside (· ∈ allowedByte reps T U V)) 0 ∧
      ∀ f ∈ support ((phase words q).address (honest := honest) reps), ∀ m, f m ∈ allowedByte reps T U V := by
  rcases q with u | ⟨root,i⟩ | ⟨root,j,i⟩ | ⟨root,r,i⟩ | ⟨seed,i⟩
  · refine ⟨isQueryBoundP_pure _ _ _,?_⟩
    intro f seen m
    simp only [phase,ReplayPass.address,support_pure,Set.mem_singleton_iff] at seen
    subst f
    exact baseAllowed m
  · refine ⟨isQueryBoundP_pure _ _ _,?_⟩
    intro f seen m
    simp only [phase,ReplayPass.address,support_pure,Set.mem_singleton_iff] at seen
    subst f
    exact baseAllowed m
  · refine ⟨isQueryBoundP_pure _ _ _,?_⟩
    intro f seen m
    simp only [phase,ReplayPass.address,jobRoute,support_pure,Set.mem_singleton_iff] at seen
    subst f
    exact transferAllowed i root j m
  · constructor
    · apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
      exact (isQueryBoundP_query_iff _ _ 0).2 (fun missing => False.elim (missing (baseAllowed _)))
    · intro f seen m
      simp [phase,ReplayPass.address,jobRoute] at seen
      obtain ⟨_,rfl⟩ := seen
      exact scalarAllowed 1 i.val ⟨.inr (.inr (.inl i)),rfl⟩ _ _
  · simp only [phase,ReplayPass.address,isQueryBoundP_pure,support_pure,Set.mem_singleton_iff,true_and]
    rintro f rfl m
    exact scalarAllowed 2 i.val ⟨.inr (.inr (.inr i)),rfl⟩ _ _

private theorem registeredPassRange (words : Fin S → Prefix128) (P : OracleComp (WalletClient honest) A)
    (pick : Nat → List (A × WalletLog honest) → PhaseIndex limbs S T U V)
    (N j : Nat) (prev : List (A × WalletLog honest)) (tape : fixedTape.World) (initial : LocalShakeCache) :
    IsQueryBoundP (allPasses reps P (fun t rows => phase words (pick t rows)) N j prev tape initial)
      (reqOutside (· ∈ allowedByte reps T U V)) 0 := by
  induction N generalizing j prev tape initial with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ k ih =>
    rw [allPasses]
    have hp := phaseAddressClean (reps := reps) (honest := honest) words (pick j prev)
    apply isQueryBoundP_bind (n := 0) (m := 0) hp.1
    intro route mem
    apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun z _ => ih _ _ _ _)
    rw [walletPass,isQueryBoundP_map_iff]
    exact anyWalletRoute _ route (hp.2 route mem) _ _

private theorem nativeRange (e : A ↪ ByteArray) (keys : Fin honest → EnrollmentSecret)
    {B : Type} (P : OracleComp (Ports honest) B) (logs : Logs honest)
    (bounded : IsQueryBoundP P (portOutside (· ∈ Set.range e)) 0) :
    IsQueryBoundP (run keys P logs) (ReplayTable.outsideImage e) 0 := by
  apply limitState P _ _ _ bounded
  rintro ((n | ⟨who,msg⟩) | msg) state safe
  · simp only [step,StateT.run,isQueryBoundP_map_iff,answer]
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun bad => False.elim bad)
  · simp only [step,StateT.run,isQueryBoundP_map_iff,answer]
    have readBound : IsQueryBoundP (raw msg) (ReplayTable.outsideImage e) 0 :=
      (isQueryBoundP_query_iff _ _ 0).2 (fun bad => False.elim (safe bad))
    apply isQueryBoundP_bind (n := 0) (m := 0) readBound
    intro dig _
    change BindingDigest at dig
    generalize Signing.randomizedSign p256XModOrder p256Generator (keys who).val
      (InnerDigestSigning.p256Representative dig) = coin
    rw [liftComp_eq_liftM]
    apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight coin)
    rintro (n | m) bad
    · exact False.elim bad
    · rfl
  · simp only [step,StateT.run,isQueryBoundP_map_iff,answer]
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun bad => False.elim (safe bad))

variable {N L : Nat} (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The actual lazy SHA experiment, including the signer's own digest queries,
uses only base bytes and the three finite replay pools at every reachable step. -/
theorem registeredRows_addressRange (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (words : Fin S → Prefix128) (shake : LocalShakeCache) (logs : Logs honest) :
    IsQueryBoundP (run keys (compiled
      (registeredRows base I v parsed req source p pk nonce wallet S T U V words shake)
      (fun _ => none)) logs) (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0 := by
  apply nativeRange
  apply forward_range
  exact registeredPassRange _ _ _ _ _ _ _ _

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
