-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestShakeFamily

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

set_option linter.unusedSimpArgs false

variable {honest : Nat} {A : Type}

def walletFixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply) :
    QueryImpl (WalletClient honest) (StateT (Signing.PassLog P256Scalar (SignRequest honest)) ProbComp)
  | .inl base => signed sha tab (.inl base)
  | .inr q => fun st => pure (Search.answersAt sha shake q,st)

def nativeAt (shake : ByteArray → Prefix128) : QueryImpl (WalletClient honest) (OracleComp (Ports honest))
  | .inl base => (Ports honest).query (.inl base)
  | .inr (.inl (.inl msg)) => (Ports honest).query (.inr msg)
  | .inr (.inl (.inr (dst,msg))) => simulateQ rawNativePort (bbsScalarView <$> nativeExpand msg dst)
  | .inr (.inr msg) => pure (shake msg)

private theorem open_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    simulateQ (Signing.Table.fixed shake) ((simulateQ (openShake sha tab) P).run st) =
      (simulateQ (walletFixed sha shake tab) P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | ((m | ⟨dst,m⟩) | m)
    · simp [openShake,signed,walletFixed,StateT.run_lift,Signing.Table.fixed,ih]
    · simp only [openShake,signed,walletFixed,StateT.run,simulateQ_pure,pure_bind]
      exact ih _ _
    · simp only [openShake,walletFixed,StateT.run,simulateQ_pure,pure_bind,Search.answersAt]
      exact ih _ _
    · simp only [openShake,walletFixed,StateT.run,simulateQ_pure,pure_bind,Search.answersAt]
      exact ih _ _
    · have step : (openShake sha tab (.inr (.inr m))).run st =
          (fun r => (r,st)) <$> (ShakeProjection.RawShake.query (.inr m) : OracleComp ShakeProjection.RawShake _) := by
          simp [openShake,StateT.run_lift]
      rw [step]
      simp only [simulateQ_map,simulateQ_spec_query,Signing.Table.fixed,map_pure,pure_bind,walletFixed,
        StateT.run,Search.answersAt]
      exact ih _ _

private theorem fixed_native (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (walletFixed sha shake tab) P).run st =
      (simulateQ (signed sha tab) (simulateQ (nativeAt shake) P)).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    rcases q with (n | ⟨i,m⟩) | ((m | ⟨dst,m⟩) | m)
    · simp only [walletFixed,nativeAt,simulateQ_spec_query,signed,StateT.run_lift,bind_assoc,pure_bind]
      exact bind_congr fun r => ih r st
    · simp only [walletFixed,nativeAt,simulateQ_spec_query,signed,StateT.run,pure_bind]
      exact ih _ _
    · simp only [walletFixed,nativeAt,simulateQ_spec_query,signed,StateT.run,pure_bind,Search.answersAt]
      exact ih _ _
    · simp only [walletFixed,nativeAt,signedRaw,simulateQ_map,nativeExpand_fixed,map_pure,StateT.run,
        pure_bind,Search.answersAt]
      exact ih _ _
    · simp only [walletFixed,nativeAt,simulateQ_pure,StateT.run_pure,StateT.run,pure_bind,Search.answersAt]
      exact ih _ _

private theorem coinsOnWallet (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (P : ProbComp A) (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (walletFixed sha shake tab) (embed (Aux := ReplayAux) (liftComp P (Search.IndexedPhysical honest)))).run st =
      (fun r => (r,st)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n cont ih =>
    rw [liftComp_bind,liftComp_query]
    have eq {X Y : Type} (P : OracleComp (Search.IndexedPhysical honest) X)
        (N : X → OracleComp (Search.IndexedPhysical honest) Y) :
        embed (Aux := ReplayAux) (P >>= N) = (embed P >>= fun r => embed (N r)) := by
      simp only [embed,simulateQ_bind]
    rw [eq,simulateQ_bind,StateT.run_bind,map_bind]
    have coin : embed (Aux := ReplayAux) (((Search.IndexedPhysical honest).query (.inl n)) :
        OracleComp (Search.IndexedPhysical honest) _) = ((WalletClient honest).query (.inl (.inl n)) :
          OracleComp (WalletClient honest) _) := by simp [embed]
    change (simulateQ (walletFixed sha shake tab) (embed (Aux := ReplayAux)
      (((Search.IndexedPhysical honest).query (.inl n)) : OracleComp (Search.IndexedPhysical honest) _))).run st >>= _ = _
    rw [coin,simulateQ_spec_query]
    simp only [walletFixed,signed,StateT.run_lift,bind_assoc,pure_bind]
    exact bind_congr ih

private theorem tape_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) (st : Signing.PassLog P256Scalar (SignRequest honest)) (tape : fixedTape.World × fixedTape.Cursor) :
    (simulateQ (walletFixed sha shake tab) ((simulateQ (relay Signing.fixedTapePassImpl) P).run tape)).run st =
      (fun z => ((z.1.1,z.2),z.1.2)) <$> (simulateQ fixedTape.answer ((simulateQ (walletFixed sha shake tab) P).run st)).run tape := by
  induction P using OracleComp.inductionOn generalizing st tape with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | aux
    · have left : (relay (Aux := ReplayAux) (Signing.fixedTapePassImpl (K := SignRequest honest) (V := Reply)) (.inl (.inl n))).run tape =
          embed (liftComp ((fixedTape.answer n).run tape) (Search.IndexedPhysical honest)) := rfl
      have right : (walletFixed sha shake tab (.inl (.inl n))).run st =
          (fun r => (r,st)) <$> (liftM (unifSpec.query n) : ProbComp _) := by simp [walletFixed,signed,StateT.run_lift]
      rw [left,right,coinsOnWallet,simulateQ_map,simulateQ_spec_query,StateT.run_map]
      simp only [bind_map_left]
      exact bind_congr fun z => ih z.1 st z.2
    · have left : (relay (Aux := ReplayAux) (Signing.fixedTapePassImpl (K := SignRequest honest) (V := Reply)) (.inl (.inr (i,m)))).run tape =
          (fun r => (r,tape)) <$> ((WalletClient honest).query (.inl (.inr (i,m))) : OracleComp (WalletClient honest) _) := by
          simp [relay,Signing.fixedTapePassImpl,StateT.run_lift,embed]
          rfl
      rw [left,simulateQ_map,simulateQ_spec_query,StateT.run_map]
      simp only [walletFixed,signed,StateT.run,simulateQ_pure,StateT.run_pure,map_pure,pure_bind]
      exact ih _ _ _
    · rw [relay_aux,simulateQ_map,simulateQ_spec_query,StateT.run_map]
      simp only [walletFixed,StateT.run,simulateQ_pure,StateT.run_pure,map_pure,pure_bind]
      exact ih _ _ _

/-- At fixed SHAKE, each actual wallet pass is the same privateness-preserving
fixed-tape pass used by the analytical signed search. The SHAKE completion
is supplied outside the wallet's coins and remains independent of the chosen
routed view. -/
theorem openPass_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A) (world : fixedTape.World) :
    simulateQ (Signing.Table.fixed shake) (openPass sha tab route P world) =
      (fun z => (z.1,z.2.1)) <$> (simulateQ fixedTape.answer
        (signedPass (sha ∘ route) tab (simulateQ (nativeAt shake) P))).run (world,fixedTape.begin) := by
  simp only [openPass,simulateQ_map,open_fixed,walletTape,StateT.run_map,signedPass,Functor.map_map]
  rw [tape_fixed,fixed_native]
  simp only [Functor.map_map]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
