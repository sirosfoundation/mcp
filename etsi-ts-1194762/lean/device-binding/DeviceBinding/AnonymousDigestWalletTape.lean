-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestSigningPass
import DeviceBinding.AnonymousProducerCoupling

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

variable {honest : Nat} {A B : Type}

/-- Rewind only the private coins originally requested by the wallet.
Signatures, XMD expansion, raw SHA and client-side lazy SHAKE are downstream. -/
noncomputable def walletTape (P : OracleComp (WalletClient honest) A) (world : fixedTape.World) :
    OracleComp (WalletClient honest) (A × fixedTape.World) :=
  (fun z => (z.1,z.2.1)) <$> (simulateQ (relay Signing.fixedTapePassImpl) P).run (world,fixedTape.begin)

private theorem walletTape_fresh (P : OracleComp (WalletClient honest) A)
    (w : FixedTape.tapeSpec.QueryCache) (cursor : FixedTape.Cursor) (fresh : FixedTape.Fresh w cursor) :
    (simulateQ (relay Signing.fixedTapePassImpl) P).run' (w,cursor) = P := by
  induction P using OracleComp.inductionOn generalizing w cursor with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run'_bind']
    rcases q with (n | req) | aux
    · change embed (liftComp ((FixedTape.answer n).run (w,cursor)) (Search.IndexedPhysical honest)) >>= _ = _
      rw [FixedTape.answer_run,randomOracle.run_eq,fresh n (cursor n) le_rfl]
      simp only [embed,liftComp_bind,liftComp_pure,map_bind,map_pure,simulateQ_bind,simulateQ_pure]
      refine (bind_assoc (m := OracleComp (WalletClient honest)) _ _ _).trans ?_
      exact bind_congr fun u => ih u _ _ (Signing.fresh_cacheQuery fresh n u)
    · change embed ((StateT.lift ((Search.IndexedPhysical honest).query (.inr req)) :
        StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Search.IndexedPhysical honest)) _).run (w,cursor)) >>= _ = _
      rw [StateT.run_lift]
      simp only [embed,simulateQ_bind,simulateQ_pure,simulateQ_spec_query,bind_assoc,pure_bind]
      exact bind_congr fun r => ih r _ _ fresh
    · rw [relay_aux]
      simp only [bind_map_left]
      exact bind_congr fun r => ih r _ _ fresh

theorem walletTape_empty (P : OracleComp (WalletClient honest) A) :
    Prod.fst <$> walletTape P fixedTape.empty = P := by
  have eq := walletTape_fresh P fixedTape.empty fixedTape.begin (fun _ _ _ => rfl)
  simpa only [StateT.run'_eq,walletTape,Functor.map_map] using eq

/-- A whole wallet pass has its own resetting ordinal and uses the public SHA
for both the actual digest and every XMD subquery. The wallet tape has already
been applied. A miss in the global lazy SHAKE cache draws its own fresh coins. -/
def addressStep (route : ByteArray → ByteArray) :
    QueryImpl (Ports honest) (StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (Requests honest)))
  | .inl (.inl n) => StateT.lift ((Requests honest).query (.inl (.inl n)))
  | .inl (.inr (who,msg)) => fun st =>
    (fun r => (r,Signing.advanceLog st (who,msg) r)) <$>
      ((Requests honest).query (.inl (.inr ⟨st.1,who,msg,route msg⟩)) : OracleComp (Requests honest) _)
  | .inr msg => StateT.lift ((Requests honest).query (.inr (route msg)))

def addressRun (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :=
  (simulateQ (addressStep route) P).run st

noncomputable def walletPass (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (world : fixedTape.World) (shake : LocalShakeCache) : OracleComp (Requests honest)
      ((A × WalletLog honest) × fixedTape.World × LocalShakeCache) :=
  (fun z => ((z.1.1.1,z.2.2),z.1.1.2,z.1.2)) <$>
    addressRun route (localRun (walletTape P world) shake) (0,[])

/-- Newest pass first, with one shared physical SHAKE cache. The caller can
also run client setup and pre-nonce reads before entering this schedule, and
supply their accumulated SHAKE cache as its starting state. -/
noncomputable def walletCollect (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (WalletClient honest) A) :
    Nat → Nat → List (A × WalletLog honest) → fixedTape.World → LocalShakeCache →
      OracleComp (Requests honest) (List (A × WalletLog honest) × fixedTape.World × LocalShakeCache)
  | 0, _, prev, world, shake => pure (prev,world,shake)
  | t+1, j, prev, world, shake => do
    let (route,P) := choose j prev
    let (out,world',shake') ← walletPass route P world shake
    walletCollect choose t (j+1) (out :: prev) world' shake'

theorem walletCollection_fixedFamily {W : Type} [Finite W] (sha : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (choose : W → Nat → List (A × WalletLog honest) →
      (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (T : Nat) (c : Cache honest) (logs : W → Logs honest) (world : fixedTape.World) (shake : LocalShakeCache) :
    let program := fun w => walletCollect (choose w) T 0 [] world shake
    ∃ addresses : List (Key honest), ∀ w,
      (Signing.Table.prefill (draw keys) addresses c >>= fun table =>
        simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) (analytical (sha w) (program w) c (logs w))) =ᵈ
      simulateQ (Signing.Table.fixed (sha w)) (run keys (compiled (program w) c) (logs w)) :=
  compiled_fixedFamily sha keys _ c logs

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
