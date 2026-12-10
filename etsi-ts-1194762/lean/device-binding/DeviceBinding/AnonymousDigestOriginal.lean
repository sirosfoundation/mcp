-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestWalletTape
import DeviceBinding.AnonymousDigestSigningResolved

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192

variable {honest : Nat} {A B : Type}

def Unused (c : Cache honest) (j : Nat) := ∀ k : Key honest, j ≤ k.1 → c k = none

private theorem nextUnused (c : Cache honest) (req : Request honest) (digest : BindingDigest)
    (r : Reply) (unused : Unused c req.ordinal) :
    Unused (Function.update c (req.key digest) (some r)) (req.ordinal+1) := by
  intro k future
  have ne : k ≠ req.key digest := by
    intro same
    have eq := congrArg Prod.fst same
    change k.1 = req.ordinal at eq
    omega
  rw [Function.update_of_ne ne]
  exact unused k (by omega)

private theorem compiled_bind (P : OracleComp (Requests honest) A) (N : A → OracleComp (Requests honest) B)
    (c : Cache honest) : compiled (P >>= N) c = (compiled P c >>= fun z => compiled (N z.1) z.2) := by
  simp only [compiled,simulateQ_bind,StateT.run_bind]

private theorem compiled_map (f : A → B) (P : OracleComp (Requests honest) A) (c : Cache honest) :
    compiled (f <$> P) c = (fun z => (f z.1,z.2)) <$> compiled P c := by
  simp only [compiled,simulateQ_map,StateT.run_map]

private theorem fixed_map (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (f : A → B) (P : OracleComp (Ports honest) A) (logs : Logs honest) :
    fixedRun sha keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> fixedRun sha keys P logs := by
  simp only [fixedRun,run,simulateQ_map,StateT.run_map]

private theorem forward_coin (n : Nat) (c : Cache honest) :
    compiled (((Requests honest).query (.inl (.inl n))) : OracleComp (Requests honest) _) c =
      (fun r => (r,c)) <$> ((Ports honest).query (.inl (.inl n)) : OracleComp (Ports honest) _) := by
  simp [compiled,forward,StateT.run_lift]

private theorem forward_sha (m : ByteArray) (c : Cache honest) :
    compiled (((Requests honest).query (.inr m)) : OracleComp (Requests honest) _) c =
      (fun r => (r,c)) <$> ((Ports honest).query (.inr m) : OracleComp (Ports honest) _) := by
  simp [compiled,forward,StateT.run_lift]

private theorem forward_sig (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (req : Request honest) (c : Cache honest) (logs : Logs honest) (unused : Unused c req.ordinal) :
    fixedRun sha keys (compiled ((Requests honest).query (.inl (.inr req))) c) logs =
      (fun z => ((z.1,Function.update c (req.key (sha req.physical)) (some z.1)),z.2)) <$>
        fixedRun sha keys ((Ports honest).query (.inl (.inr (req.who,req.physical)))) logs := by
  simp only [compiled,simulateQ_spec_query,forward,StateT.run,fixedBind,readSHA,pure_bind,
    unused (req.key (sha req.physical)) le_rfl,fixedPure,map_eq_bind_pure_comp]
  rfl

/-- On the original pass every signing request uses a new ordinal. The
additional client SHA lookup agrees with the physical byte signer's own
digest read. Projection preserves the wallet result and the entire signed
physical history from any starting logs. -/
theorem addressRun_original (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) (c : Cache honest)
    (logs : Logs honest) (unused : Unused c st.1) :
    (fun z => (z.1.1.1,z.2)) <$> fixedRun sha keys (compiled (addressRun route P st) c) logs =
      fixedRun sha keys (simulateQ (translatePort route) P) logs := by
  induction P using OracleComp.inductionOn generalizing st c logs with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [addressRun,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,compiled_bind,fixedBind,
      map_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | m
    · have step : (addressStep route (.inl (.inl n))).run st =
          (fun r => (r,st)) <$> ((Requests honest).query (.inl (.inl n)) : OracleComp (Requests honest) _) := by
          simp [addressStep,StateT.run_lift]
      rw [step,compiled_map,forward_coin]
      simp only [fixed_map,bind_map_left,translatePort]
      exact bind_congr fun z => ih z.1 st c z.2 unused
    · let req : Request honest := ⟨st.1,i,m,route m⟩
      change ((fixedRun sha keys (compiled ((fun r => (r,Signing.advanceLog st (i,m) r)) <$>
        ((Requests honest).query (.inl (.inr req)) : OracleComp (Requests honest) _)) c) logs) >>= _) = _
      rw [compiled_map,fixed_map,forward_sig sha keys req c logs unused]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,translatePort,req] at ih ⊢
      exact bind_congr fun z => ih z.1 _ _ z.2 (nextUnused c req (sha req.physical) z.1 unused)
    · have step : (addressStep route (.inr m)).run st =
          (fun r => (r,st)) <$> ((Requests honest).query (.inr (route m)) : OracleComp (Requests honest) _) := by
          simp [addressStep,StateT.run_lift]
      rw [step,compiled_map,forward_sha]
      simp only [fixed_map,bind_map_left,translatePort]
      exact bind_congr fun z => ih z.1 st c z.2 unused

/-- A fresh private wallet tape and digest-signing cache recover the ordinary
public client. The originating SHAKE cache and the challenger's physical
signing log may contain the entire prehistory. The returned SHAKE cache and
every successful physical signature are retained together with the output. -/
theorem walletPass_original (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (shake : LocalShakeCache) (logs : Logs honest) :
    (fun z => ((z.1.1.1.1,z.1.1.2.2),z.2)) <$>
      fixedRun sha keys (compiled (walletPass route P fixedTape.empty shake) (fun _ => none)) logs =
    fixedRun sha keys (simulateQ (translatePort route) (localRun P shake)) logs := by
  have first := addressRun_original route sha keys (localRun (walletTape P fixedTape.empty) shake)
    (0,[]) (fun _ => none) logs (fun _ _ => rfl)
  let forget : ((A × fixedTape.World) × LocalShakeCache) → A × LocalShakeCache := fun z => (z.1.1,z.2)
  have project := congrArg (fun Q => (fun z => (forget z.1,z.2)) <$> Q) first
  simp only [walletPass,compiled_map,fixed_map,Functor.map_map]
  simp only [Functor.map_map] at project
  refine project.trans ?_
  rw [← fixed_map, ← simulateQ_map]
  have remove : forget <$> localRun (walletTape P fixedTape.empty) shake = localRun P shake := by
    have same := congrArg (fun Q => localRun Q shake) (walletTape_empty P)
    simpa only [localRun,simulateQ_map,StateT.run_map] using same
  rw [remove]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
