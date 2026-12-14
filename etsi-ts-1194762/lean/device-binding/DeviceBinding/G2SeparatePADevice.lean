-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2SeparatePARounds

/-! # The real salted device preparation with retained PA responders -/

open OracleComp OracleSpec Socket ENNReal

namespace DeviceBinding.AcceptedTranscript.G2.SeparatePA

open CanonicalFourSlot SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg) (w : Witness C)

abbrev FullAnswer := MixedChallenge .separatePA C.stmt.commitments.length cfg.reps cfg.bc
abbrev FullTable := Cache Key (FullAnswer C)
abbrev Projected := Output BlsG1 TomPoint Key cfg C.stmt.commitments.length (FullAnswer C)

private abbrev Input := PreparedInput BlsG1 TomPoint cfg C.stmt.commitments.length
private abbrev Rho := Fin C.stmt.commitments.length → TomScalar
private abbrev Transfers := List (TransferPrepared BlsG1 TomPoint
  (Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound))

private def folded (rho : Rho C) :=
  transferFoldedBlindings cfg.bx (C.stmt.commitments.length / 2) (List.ofFn fun j => (w.m j, rho j))

private noncomputable def afterSign (rho : Rho C) (tr : List (Transfers C))
    (oc : OnCurve.Prepared TomPoint) :
    Option DeviceSignatureWithScale → ProbComp (Input C × List Held)
  | none => pure ((tomValues C w rho, none), [])
  | some (salt,K,zeta) => do
    let T := tomValues C w rho
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let Q := w.d • p256Generator
    let W := Q + deviceH p256_order_annihilates h K
    let link ← prepareLink C.GT C.HT (foldTom cfg.bx (List.ofFn T)) Q W K h zeta (folded C w rho)
    pure ((T, some ⟨salt,K,tr,oc,link.1⟩), link.2)

/-- The transfer masks, on-curve commitment and capped salted signature use the
same randomness and order as the registered holder. Only the final link step
retains more private state. -/
noncomputable def prepareDevice : ProbComp (Input C × List Held) := do
  let rho ← $ᵗ Rho C
  let tr ← prepareTransferSets (fun i : Fin (C.stmt.commitments.length * cfg.reps) =>
    let j := (finProdFinEquiv.symm i).1
    prepareTransferEntry cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j)) C.sets
  let T := tomValues C w rho
  let F := foldTom cfg.bx (List.ofFn T)
  let rQ := folded C w rho
  let Q := p256Coordinates (w.d • p256Generator)
  let oc ← OnCurve.prepare C.GT C.HT F.1 F.2 Q.1 Q.2 rQ.1 rQ.2
  cappedDeviceSignatureWithScale w.d (C.message T) C.digest C.cap >>= afterSign C w rho tr oc

private noncomputable def afterSignBase (rho : Rho C) (tr : List (Transfers C))
    (oc : OnCurve.Prepared TomPoint) :
    Option DeviceSignatureWithScale → ProbComp (Input C)
  | none => pure (tomValues C w rho, none)
  | some (salt,K,zeta) => do
    let T := tomValues C w rho
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let Q := w.d • p256Generator
    let W := Q + deviceH p256_order_annihilates h K
    let link ← LinkSMPrivacy.prepare C.GT C.HT (foldTom cfg.bx (List.ofFn T)) Q W K h zeta (folded C w rho)
    pure (T, some ⟨salt,K,tr,oc,link⟩)

private theorem afterSign_project (rho : Rho C) (tr : List (Transfers C))
    (oc : OnCurve.Prepared TomPoint) (answer : Option DeviceSignatureWithScale) :
    Prod.fst <$> afterSign C w rho tr oc answer = afterSignBase C w rho tr oc answer := by
  rcases answer with _ | ⟨salt,K,zeta⟩
  · simp only [afterSign, afterSignBase, map_pure]
  · simp only [afterSign, afterSignBase, map_bind, map_pure, ← prepareLink_project, bind_map_left]

theorem prepareDevice_project :
    Prod.fst <$> prepareDevice C w = SharedBitLocalPrivacy.prepare C w := by
  simp only [prepareDevice, map_bind, afterSign_project]
  rfl

theorem prepareDevice_valid (hd : w.d ≠ 0)
    {T : Fin C.stmt.commitments.length → TomPoint}
    {p : Prepared BlsG1 TomPoint cfg C.stmt.commitments.length} {rs : List Held}
    (hp : ((T,some p),rs) ∈ support (prepareDevice C w)) :
    p.link.rounds.length = 128 ∧
    List.Forall₂ (ValidHeld C.GT C.HT p.link.C_W) (p.link.rounds.map Prod.fst) rs := by
  simp only [prepareDevice, mem_support_bind_iff] at hp
  obtain ⟨rho, _, sets, _, oc, _, signed, hSigned, hp⟩ := hp
  rcases signed with _ | ⟨salt,K,zeta⟩
  · simp [afterSign] at hp
  simp only [afterSign, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨link, hLink, hp⟩ := hp
  cases hp
  let Q := w.d • p256Generator
  let h := deviceSignatureRepresentative (C.digest (C.message (tomValues C w rho) salt))
  obtain ⟨sig, hs, hPoint, hScale, _, _⟩ := cappedDeviceSignatureWithScale_supported hd
    (C.message (tomValues C w rho)) C.digest C.cap hSigned
  change Signing.verificationPoint p256Generator Q h sig = K at hPoint
  have hK : K ≠ 0 := by rw [← hPoint]; exact hs.2.2.1
  obtain ⟨hz, hW⟩ := LinkSMPrivacy.signing_implies_link Q h sig hs
  change sig.2 / sig.1 ≠ 0 at hz
  change Q + deviceH p256_order_annihilates h (Signing.verificationPoint p256Generator Q h sig) =
    (sig.2 / sig.1) • Signing.verificationPoint p256Generator Q h sig at hW
  rw [hPoint, ← hScale] at hW
  exact ⟨(prepareLink_count hLink).1, prepareLink_valid hK (hScale ▸ hz) hW hLink⟩

abbrev BaseAnswer := MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc
abbrev Choice := ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc × List TransferPayload

def liftCandidate {limbs reps bits : Nat} {A : Type}
    (c : RootProgramming.Candidate Key (MixedChallenge .sharedBit limbs reps bits) A) :
    RootProgramming.Candidate Key (MixedChallenge .separatePA limbs reps bits) A :=
  ⟨c.key, fun raw => c.respond (project raw)⟩

private def candidate (codec : PointEncoding BlsG1 TomPoint)
    (T : Fin C.stmt.commitments.length → TomPoint)
    (p : Prepared BlsG1 TomPoint cfg C.stmt.commitments.length) (ready : Transfers C) :
    RootProgramming.Candidate Key (BaseAnswer C) (Choice C) :=
  let key := (mixedEncoder codec).address ⟨C.message T p.salt, p.K, ready.map Prod.fst, p.oc.1,
    p.link.C_W, p.link.link.1, p.link.rounds.map Prod.fst⟩
  ⟨key, fun raw =>
    let c := raw.2.2
    let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) :=
      c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    ((ready.map (finalizeTransferEntry vector)).mapM Prod.snd).map (c, ·)⟩

def candidates (codec : PointEncoding BlsG1 TomPoint) (input : Input C) :
    List (RootProgramming.Candidate Key (BaseAnswer C) (Choice C)) :=
  match input with
  | (_,none) => []
  | (T,some p) => p.transfers.map (candidate C codec T p)

def render {A : Type} (input : Input C) (r : RootProgramming.Result Key A (Choice C)) :
    Output BlsG1 TomPoint Key cfg C.stmt.commitments.length A :=
  let view := match input with
    | (T,none) => (T, none)
    | (T,some p) =>
      let tr : TransferSelectionView BlsG1 TomPoint :=
        ⟨(p.transfers.take r.entered.length).map (List.map Prod.fst), r.selected.map Prod.snd⟩
      let chosen := (r.selected.map Prod.fst).getD C.fallback
      (T, some (p.salt, p.K, tr, bodyView tr.selected.isSome
        (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
        (LinkSMPrivacy.finalize chosen p.link)))
  ⟨view, r.entered, r.cache⟩

/-- One holder-internal execution. The lazy candidate loop queries the full
mixed table, retaining every PA word and the private responders until release. -/
noncomputable def device (codec : PointEncoding BlsG1 TomPoint) (cache : FullTable C) :
    ProbComp (Projected C × List Held) := do
  let p ← prepareDevice C w
  let result ← RootProgramming.lazy ((candidates C codec p.1).map liftCandidate) cache
  pure (render C p.1 result, p.2)

private theorem lift_candidates (codec : PointEncoding BlsG1 TomPoint) (input : Input C) :
    (candidates C codec input).map liftCandidate =
      (match input with
      | (_,none) => []
      | (T,some p) => p.transfers.map (fun ready => liftCandidate (candidate C codec T p ready))) := by
  rcases input with ⟨T, _ | p⟩
  · rfl
  · simp [candidates, Function.comp_def]

theorem device_erase (codec : PointEncoding BlsG1 TomPoint) (cache : FullTable C) :
    Prod.fst <$> device C w codec cache =
      realProjected C (mixedEncoder codec) (fun answer => (project answer).2.2) w cache := by
  simp only [device, map_bind, bind_pure_comp, Functor.map_map, lift_candidates]
  unfold realProjected
  rw [← prepareDevice_project C w, bind_map_left]
  apply bind_congr
  rintro ⟨⟨T,_ | p⟩,rs⟩ <;> rfl

theorem device_abort_le (codec : PointEncoding BlsG1 TomPoint) (cache : FullTable C)
    (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let o ← device C w codec cache}[aborts o.1.view] ≤ signerTail +
      (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets := by
  have bound := realProjected_abort_le C (mixedEncoder codec) (fun answer => (project answer).2.2)
    w cache hm signerTail hRetry
  rw [← device_erase C w codec cache, prEvent_map] at bound
  exact bound

private theorem round_firsts {limbs reps bits : Nat} (c : ChallengeWords .sharedBit limbs reps bits)
    (p : LinkSMPrivacy.Prepared TomPoint) (hn : p.rounds.length = 128) :
    (LinkSMPrivacy.finalize c p).rounds.map Prod.fst = p.rounds.map Prod.fst := by
  have h (bs : List Bool) (rs : List (SMPrivacy.Prepared TomPoint)) (len : bs.length = rs.length) :
      (bs.zipWith SMPrivacy.finalize rs).map Prod.fst = rs.map Prod.fst := by
    induction bs generalizing rs with
    | nil => cases rs <;> simp_all
    | cons b bs ih =>
      cases rs with
      | nil => simp at len
      | cons r rs =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        simp only [List.zipWith_cons_cons, List.map_cons, ih rs len]
        rfl
  exact h _ _ (List.length_ofFn.trans hn.symm)

/-- The selected body carries the same 128 first messages as the actual
private preparations, even after earlier transfer sets were rejected. -/
theorem device_valid (codec : PointEncoding BlsG1 TomPoint) (cache : FullTable C)
    (hd : w.d ≠ 0) {out : Projected C} {rs : List Held}
    (ho : (out,rs) ∈ support (device C w codec cache))
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt}
    {K : P256Point} {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint}
    (hv : out.view = (T, some (salt,K,tr,body))) :
    List.Forall₂ (ValidHeld C.GT C.HT body.linked) body.rounds rs := by
  simp only [device, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨⟨⟨T',_ | p⟩,ps⟩,hp,r,_,he⟩ := ho
  · cases he
    cases hv
  · cases he
    obtain ⟨len, valid⟩ := prepareDevice_valid C w hd hp
    simp only [render, Prod.mk.injEq, Option.some.injEq] at hv
    obtain ⟨_,_,_,_,rfl⟩ := hv
    simp only [bodyView, round_firsts _ p.link len]
    exact valid

section Lazy

variable {limbs reps bits : Nat} {A : Type}
local notation "Full" => MixedChallenge Profile.separatePA limbs reps bits
local notation "Base" => MixedChallenge Profile.sharedBit limbs reps bits

private def projectResult (r : RootProgramming.Result Key Full A) : RootProgramming.Result Key Base A :=
  ⟨projectCache r.cache, r.entered.map (Prod.map id project), r.selected⟩

private noncomputable def fetch {D : Type} [SampleableType D] (key : Key) (c : Cache Key D) : ProbComp D :=
  match c key with
  | none => $ᵗ D
  | some a => pure a

private theorem project_fetch (key : Key) (cache : Cache Key Full) :
    project <$> fetch key cache =ᵈ fetch key (projectCache cache) := by
  cases h : cache key with
  | none =>
    simp only [fetch, projectCache, h, Option.map_none]
    exact project_uniform limbs reps bits
  | some a =>
    simp only [fetch, projectCache, h, Option.map_some, map_pure]
    exact EvalDistEq.rfl

private theorem project_update (key : Key) (cache : Cache Key Full) (a : Full) :
    projectCache (Function.update cache key (some a)) =
      Function.update (projectCache cache) key (some (project a)) := by
  funext k
  by_cases e : k = key
  · subst k
    simp [projectCache]
  · simp [projectCache, Function.update_of_ne e]

private theorem lazy_cons {D : Type} [SampleableType D] (c : RootProgramming.Candidate Key D A)
    (cs : List (RootProgramming.Candidate Key D A)) (cache : Cache Key D) :
    RootProgramming.lazy (c :: cs) cache = (do
      let a ← fetch c.key cache
      let next := Function.update cache c.key (some a)
      match c.respond a with
      | none => RootProgramming.extend c a <$> RootProgramming.lazy cs next
      | some o => pure ⟨next, [(c.key,a)], some o⟩) := by
  rw [RootProgramming.lazy]
  unfold fetch
  cases cache c.key <;> rfl

private theorem project_lazy (cs : List (RootProgramming.Candidate Key Base A))
    (cache : Cache Key Full) :
    projectResult <$> RootProgramming.lazy (cs.map liftCandidate) cache =ᵈ
      RootProgramming.lazy cs (projectCache cache) := by
  induction cs generalizing cache with
  | nil =>
    simp only [List.map_nil, RootProgramming.lazy, map_pure]
    exact EvalDistEq.rfl
  | cons c cs ih =>
    rw [List.map_cons, lazy_cons, lazy_cons, map_bind]
    refine EvalDistEq.trans ?_ ((project_fetch c.key cache).bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.rfl.bind fun a => ?_
    cases h : c.respond (project a) with
    | none =>
      have law := (ih (Function.update cache c.key (some a))).map
        (RootProgramming.extend c (project a))
      rw [Functor.map_map, project_update] at law
      simp only [liftCandidate, h, Functor.map_map]
      exact law
    | some v =>
      simp only [liftCandidate, h, map_pure, projectResult, project_update, List.map_cons, List.map_nil]
      exact EvalDistEq.rfl

end Lazy

def projectOutput (z : Projected C × List Held) :
    Output BlsG1 TomPoint Key cfg C.stmt.commitments.length (BaseAnswer C) :=
  ⟨z.1.view, z.1.entered.map (Prod.map id project), projectCache z.1.cache⟩

private theorem project_render (p : Input C) (rs : List Held)
    (r : RootProgramming.Result Key (FullAnswer C) (Choice C)) :
    projectOutput C (render C p r, rs) = render C p (projectResult r) := by
  rcases p with ⟨T, _ | v⟩
  · rfl
  · simp only [projectOutput, render, projectResult, List.length_map]

/-- Erasure recovers the existing registered device run on the projected cache
in law, with the whole trace of failed and selected candidates. -/
theorem device_project (codec : PointEncoding BlsG1 TomPoint) (cache : FullTable C) :
    projectOutput C <$> device C w codec cache =ᵈ realMixed codec C w (projectCache cache) := by
  simp only [device, map_bind, bind_pure_comp, Functor.map_map]
  unfold realMixed realProjected
  rw [← prepareDevice_project C w, bind_map_left]
  refine EvalDistEq.rfl.bind fun p => ?_
  have law := (project_lazy (candidates C codec p.1) cache).map (render C p.1)
  rw [Functor.map_map] at law
  simp only [project_render]
  rcases p with ⟨⟨T,_ | q⟩,s⟩ <;> exact law

end DeviceBinding.AcceptedTranscript.G2.SeparatePA
