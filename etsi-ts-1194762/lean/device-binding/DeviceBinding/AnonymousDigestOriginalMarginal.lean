-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestOriginal

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A B : Type}

/-- Retain the original value alongside an arbitrary adaptive replay
continuation. The continuation receives the actual original wallet result,
logical signing history and updated wallet and SHAKE state. The outer
compiler retains a single digest-aware cache and physical history. -/
noncomputable def afterWallet (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (shake : LocalShakeCache)
    (next : ((A × WalletLog honest) × fixedTape.World × LocalShakeCache) → OracleComp (Requests honest) B) :
    OracleComp (Requests honest) (A × B) := do
  let view ← walletPass route P fixedTape.empty shake
  Prod.mk view.1.1 <$> next view

private theorem fixedCompiled_map (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (f : A → B) (P : OracleComp (Requests honest) A) (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (f <$> P) c) logs =
      (fun z => ((f z.1.1,z.1.2),z.2)) <$> fixedRun sha keys (compiled P c) logs := by
  simp only [fixedRun,compiled,run,simulateQ_map,StateT.run_map]

private theorem fixedCompiled_bind (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (N : A → OracleComp (Requests honest) B) (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (P >>= N) c) logs = (fixedRun sha keys (compiled P c) logs >>= fun z =>
      fixedRun sha keys (compiled (N z.1.1) z.1.2) z.2) := by
  simp only [compiled,simulateQ_bind,StateT.run_bind,fixedBind]

theorem afterWallet_fixedOriginal (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (shake : LocalShakeCache) (logs : Logs honest)
    (next : ((A × WalletLog honest) × fixedTape.World × LocalShakeCache) → OracleComp (Requests honest) B) :
    (fun z => z.1.1.1) <$> fixedRun sha keys (compiled (afterWallet route P shake next) (fun _ => none)) logs =ᵈ
      (fun z => z.1.1) <$> fixedRun sha keys (simulateQ (translatePort route) (localRun P shake)) logs := by
  have law := congrArg (fun Q => (fun z => z.1.1) <$> Q) (walletPass_original route sha keys P shake logs)
  simp only [Functor.map_map] at law
  rw [← law]
  simp only [afterWallet,fixedCompiled_bind,map_bind,fixedCompiled_map,Functor.map_map]
  rw [map_eq_bind_pure_comp]
  apply _root_.EvalDistEq.bind_right
  intro z
  rw [map_eq_bind_pure_comp]
  exact OracleComp.EvalDistEq.bind_const _ (pure z.1.1.1.1 : ProbComp _)

/-- The first-pass marginal preserves the client output, final public SHAKE
cache and full physical signing history at every initial public SHA cache. Any
later public observation may resume on the very SHA table used by the pass. -/
theorem walletPass_original_lazy (route : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : SharedShaXmd.Cache) (resume : ((A × LocalShakeCache) × Logs honest) → OracleComp Raw B) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (run keys (compiled (walletPass route P fixedTape.empty shake) (fun _ => none)) logs >>= fun z =>
        resume ((z.1.1.1.1,z.1.1.2.2),z.2)) initial =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (run keys (simulateQ (translatePort route) (localRun P shake)) logs >>= resume) initial := by
  apply rawRun_eq_of_fixed
  intro sha
  have law := walletPass_original route sha keys P shake logs
  simp only [fixedRun] at law
  simp only [simulateQ_bind]
  rw [← law, bind_map_left]

private theorem wider (P : OracleComp Raw A) (small big : List ByteArray)
    (bound : IsQueryBoundP P (fun t => Signing.Table.outside small t = true) 0)
    (incl : small ⊆ big) : IsQueryBoundP P (fun t => Signing.Table.outside big t = true) 0 := by
  apply IsQueryBoundP.of_imp _ bound
  rintro (n | k) h
  · exact h
  · simp only [Signing.Table.outside, decide_eq_true_eq] at h ⊢
    exact fun mem => h (incl mem)

theorem rawRun_law (P Q : OracleComp Raw A) (initial : SharedShaXmd.Cache)
    (same : ∀ sha : ByteArray → BindingDigest,
      simulateQ (Signing.Table.fixed sha) P =ᵈ simulateQ (Signing.Table.fixed sha) Q) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) Q initial := by
  obtain ⟨p,hp⟩ := Signing.Table.finiteKeys P
  obtain ⟨q,hq⟩ := Signing.Table.finiteKeys Q
  let both := p ++ q
  have lp := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P both 0 initial
    (wider P p both hp (fun _ h => List.mem_append_left _ h))
  have rq := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) Q both 0 initial
    (wider Q q both hq (fun _ h => List.mem_append_right _ h))
  exact lp.symm.trans ((_root_.EvalDistEq.bind_right _ (fun (c : SharedShaXmd.Cache) => same (fun k => (c k).getD 0))).trans rq)

theorem afterWallet_original_lazy (route : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : SharedShaXmd.Cache)
    (next : ((A × WalletLog honest) × fixedTape.World × LocalShakeCache) → OracleComp (Requests honest) B) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      ((fun z => z.1.1.1) <$> run keys (compiled (afterWallet route P shake next) (fun _ => none)) logs) initial =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      ((fun z => z.1.1) <$> run keys (simulateQ (translatePort route) (localRun P shake)) logs) initial := by
  apply rawRun_law
  intro sha
  simp only [simulateQ_map]
  exact afterWallet_fixedOriginal route sha keys P shake logs next

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
