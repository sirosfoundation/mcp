-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestBase

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {C A B : Type}

abbrev WalletView (honest : Nat) (A : Type) := (A × WalletLog honest) × Rewinding.fixedTape.World × LocalShakeCache

/-- Setup runs once and can sample coins, query either public table and retain
an arbitrary public context. Only the subsequent wallet receives a rewound
private tape. All phases use one native challenger and the same SHAKE cache. -/
noncomputable def afterPrefix (route : ByteArray → ByteArray) (setup : OracleComp (WalletClient honest) C)
    (first : C → OracleComp (WalletClient honest) A)
    (next : C → WalletView honest A → OracleComp (Requests honest) B) : OracleComp (Ports honest) (A × B) := do
  let (ctx,shake) ← simulateQ (translatePort route) (localRun setup (fun _ => none))
  Prod.fst <$> compiled (afterWallet route (first ctx) shake (next ctx)) (fun _ => none)

private theorem nativeMap (f : A → B) (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) :
    fixedRun sha keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> fixedRun sha keys P logs := by
  simp only [fixedRun,run,simulateQ_map,StateT.run_map]

theorem afterPrefix_fixedOriginal (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (setup : OracleComp (WalletClient honest) C)
    (first : C → OracleComp (WalletClient honest) A)
    (next : C → WalletView honest A → OracleComp (Requests honest) B) (logs : Logs honest) :
    (fun z => z.1.1) <$> fixedRun sha keys (afterPrefix route setup first next) logs =ᵈ
      Prod.fst <$> fixedRun sha keys (simulateQ (translatePort route) (clientProgram (setup >>= first))) logs := by
  have split : localRun (setup >>= first) (fun _ => none) =
      (localRun setup (fun _ => none) >>= fun z => localRun (first z.1) z.2) := by
    simp only [localRun,simulateQ_bind,StateT.run_bind]
  simp only [afterPrefix,clientProgram,split,simulateQ_map,simulateQ_bind,fixedBind,nativeMap,map_bind,Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro z
  exact afterWallet_fixedOriginal route sha keys (first z.1.1) z.1.2 z.2 (next z.1.1)

/-- The prefix and its observed context are sampled from the actual physical
table, even if they adaptively read cells used by the original or its replay.
After all replay work the retained output has the ordinary unframed client law. -/
theorem afterPrefix_baseOriginal (keys : Fin honest → EnrollmentSecret) (setup : OracleComp (WalletClient honest) C)
    (first : C → OracleComp (WalletClient honest) A)
    (next : C → WalletView honest A → OracleComp (Requests honest) B) (logs : Logs honest) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      ((fun z => z.1.1) <$> run keys (afterPrefix (replayAddress 0) setup first next) logs) (fun _ => none) =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (Prod.fst <$> run keys (clientProgram (setup >>= first)) logs) (fun _ => none) := by
  let encode : ByteArray ↪ ByteArray := ReplayTable.baseTag.trans ReplayTable.addressMap
  have framed : (encode : ByteArray → ByteArray) = replayAddress 0 := rfl
  have rhs := native_route_original encode keys (clientProgram (setup >>= first)) logs logs
  rw [framed] at rhs
  refine EvalDistEq.trans ?_ rhs
  apply rawRun_law
  intro sha
  simp only [simulateQ_map]
  exact afterPrefix_fixedOriginal _ _ _ _ _ _ _

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
