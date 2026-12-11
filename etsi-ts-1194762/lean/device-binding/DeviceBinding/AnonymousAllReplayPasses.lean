-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousAuxiliaryExecution
import DeviceBinding.AnonymousSearchPass

/-! A single native client runs the original, physical SHAKE alternatives
and all auxiliary SHA trials. It has no access to the underlying public table,
issuer signing secret, or device secrets. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon Rewinding

variable {honest limbs : Nat} {A Q : Type}
local notation "Row" => A × WalletLog honest

inductive ReplayPass (limbs : Nat) where
  | original
  | shake (address : ByteArray) (word : Prefix128)
  | bbsSeed (seed : BindingDigest) (trial : Nat)
  | auxiliary (root : BindingDigest) (payload : ByteArray) (job : AuxiliaryJob limbs)

def ReplayPass.address (reps : Nat) : ReplayPass limbs → OracleComp (Requests honest) (ByteArray → ByteArray)
  | .original | .shake .. => pure (replayAddress 0)
  | .bbsSeed seed trial => pure (scalarPoolRoute 2 trial (blockKey seed.val 1 bbsTag))
  | .auxiliary root payload j => jobRoute reps root payload j

def ReplayPass.fixed (H : ByteArray → BindingDigest) (reps : Nat) : ReplayPass limbs → ByteArray → ByteArray
  | .original | .shake .. => replayAddress 0
  | .bbsSeed seed trial => scalarPoolRoute 2 trial (blockKey seed.val 1 bbsTag)
  | .auxiliary root payload j => routed H reps root payload j

def ReplayPass.wallet (P : OracleComp (WalletClient honest) A) : ReplayPass limbs → OracleComp (WalletClient honest) A
  | .original | .auxiliary .. | .bbsSeed .. => P
  | .shake address word => simulateQ (Search.shakeStep address word) P

theorem ReplayPass.resolve (H : ByteArray → BindingDigest) (tab : Key honest → Reply) (reps : Nat)
    (j : ReplayPass limbs) :
    simulateQ (resolved H tab) (j.address reps) = pure (j.fixed H reps) := by
  cases j with
  | original | shake | bbsSeed => rfl
  | auxiliary root payload job => exact jobRoute_resolved H tab reps root payload job

/-- Selection depends only on the returned rows. The caller can keep the
first row as the common center even when later jobs return different wires. -/
noncomputable def allPasses (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (pick : Nat → List Row → ReplayPass limbs) :
    Nat → Nat → List Row → fixedTape.World → LocalShakeCache →
      OracleComp (Requests honest) (List Row × fixedTape.World × LocalShakeCache)
  | 0, _, prev, tape, shake => pure (prev,tape,shake)
  | k+1, j, prev, tape, shake => do
    let pass := pick j prev
    let route ← pass.address reps
    let (row,tape',shake') ← walletPass route (pass.wallet P) tape shake
    allPasses reps P pick k (j+1) (row::prev) tape' shake'

theorem allPasses_resolved (H : ByteArray → BindingDigest) (tab : Key honest → Reply) (reps : Nat)
    (P : OracleComp (WalletClient honest) A) (pick : Nat → List Row → ReplayPass limbs)
    (T j : Nat) (prev : List Row) (tape : fixedTape.World) (shake : LocalShakeCache) :
    simulateQ (resolved H tab) (allPasses reps P pick T j prev tape shake) =
      simulateQ (resolved H tab) (walletCollect (fun i rows =>
        let pass := pick i rows
        (pass.fixed H reps,pass.wallet P)) T j prev tape shake) := by
  induction T generalizing j prev tape shake with
  | zero => rfl
  | succ k ih =>
    simp only [allPasses,walletCollect,simulateQ_bind,ReplayPass.resolve,pure_bind]
    exact bind_congr fun z => ih _ _ _ _

/-- On a fixed public table the physically computed public routes have the
same entire returned state as evaluating those selectors at the table.
The native challenger receives only public byte queries. -/
theorem allPasses_fixedRows (H : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (reps : Nat) (P : OracleComp (WalletClient honest) A) (pick : Nat → List Row → ReplayPass limbs)
    (T : Nat) (initial : LocalShakeCache) (logs : Logs honest) :
    (fun z => z.1.1) <$> fixedRun H keys (compiled
      (allPasses reps P pick T 0 [] fixedTape.empty initial) (fun _ => none)) logs =ᵈ
      (fun z => z.1.1) <$> fixedRun H keys (compiled (walletCollect (fun i rows =>
        let pass := pick i rows
        (pass.fixed H reps,pass.wallet P)) T 0 [] fixedTape.empty initial) (fun _ => none)) logs := by
  let left := allPasses reps P pick T 0 [] fixedTape.empty initial
  let right := walletCollect (fun i rows =>
    let pass := pick i rows
    (pass.fixed H reps,pass.wallet P)) T 0 [] fixedTape.empty initial
  obtain ⟨addresses,law⟩ := compiled_resolvedFamily (fun _ : Bool => H) keys
    (fun b => if b then left else right) (fun _ => logs)
  refine (law true).symm.trans (EvalDistEq.trans ?_ (law false))
  apply _root_.EvalDistEq.bind_right
  intro tab
  change simulateQ (resolved H (fun k => (tab k).getD none)) left =ᵈ
    simulateQ (resolved H (fun k => (tab k).getD none)) right
  dsimp only [left,right]
  rw [allPasses_resolved]

/-- The probability experiment may prefill once for all public SHA worlds
and then draw one eager response family. This includes independently selected
SHAKE, transfer, link, PA and BBS alternatives on one native signing schedule. -/
theorem allPasses_eagerFamily {W : Type} [Finite W] [Finite Q] (H : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (pass : W → Q → ReplayPass limbs) (pick : W → Nat → List Row → Q) (T : Nat)
    (logs : W → Logs honest) (initial : LocalShakeCache) :
    ∃ (signedAddrs : List (Key honest)) (shakeAddrs : Cache honest → List ByteArray), ∀ w,
      (do let s ← Signing.Table.prefill (draw keys) signedAddrs (fun _ => none)
          let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakeAddrs s) initial
          let family ← fixedTape.eagerTable (fun q =>
            let j := pass w q
            signedPass ((H w) ∘ j.fixed (H w) reps) (fun k => (s k).getD none)
              (simulateQ (nativeAt (fun k => (t k).getD 0)) (j.wallet P)))
          pure (evalCollect family (pick w) T 0 [])) =ᵈ
      ((fun z => z.1.1.1) <$> fixedRun (H w) keys (compiled
        (allPasses reps P (fun i rows => pass w (pick w i rows)) T 0 [] fixedTape.empty initial)
        (fun _ => none)) (logs w)) := by
  let views := fun w q =>
    let j := pass w q
    (j.fixed (H w) reps,j.wallet P)
  obtain ⟨s,t,law⟩ := walletCollect_eagerFamily H keys views pick T logs initial
  refine ⟨s,t,fun w => (law w).trans ?_⟩
  have eq := (allPasses_fixedRows (H w) keys reps P (fun i rows => pass w (pick w i rows)) T initial (logs w)).symm.map Prod.fst
  simpa only [Functor.map_map,Function.comp_def] using eq

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
