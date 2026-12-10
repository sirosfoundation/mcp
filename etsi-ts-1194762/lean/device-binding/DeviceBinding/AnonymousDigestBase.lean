-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestOriginalMarginal
import DeviceBinding.AnonymousReplayTableConcrete

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A B : Type}

private theorem output_route (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A) (logs virtual : Logs honest) :
    Prod.fst <$> fixedRun sha keys (simulateQ (translatePort route) P) logs =
      Prod.fst <$> fixedRun (sha ∘ route) keys P virtual := by
  induction P using OracleComp.inductionOn generalizing logs virtual with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,fixedBind,map_bind]
    rcases q with (n | ⟨i,m⟩) | m
    · simp only [translatePort,fixedCoin,bind_map_left]
      exact bind_congr fun r => ih r logs virtual
    · let req : Request honest := ⟨0,i,m,route m⟩
      let req' : Request honest := ⟨0,i,m,m⟩
      rw [show translatePort route (.inl (.inr (i,m))) =
        ((Ports honest).query (.inl (.inr (req.who,req.physical))) : OracleComp (Ports honest) _) from rfl,
        sign sha keys req logs,sign (sha ∘ route) keys req' virtual,bind_map_left,bind_map_left]
      exact bind_congr fun r => ih r _ _
    · simp only [translatePort,readSHA,pure_bind]
      exact ih _ logs virtual

private theorem fixed_embed (encode : ByteArray ↪ ByteArray) (sha : ByteArray → BindingDigest)
    (P : OracleComp Raw A) :
    simulateQ (Signing.Table.fixed sha) (ReplayTable.embedProgram encode P) =
      simulateQ (Signing.Table.fixed (sha ∘ encode)) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [ReplayTable.embedProgram,simulateQ_bind,simulateQ_spec_query] at ih ⊢
    cases q <;> simp only [ReplayTable.embedStep,simulateQ_spec_query,Signing.Table.fixed,pure_bind,Function.comp_apply]
    · exact bind_congr ih
    · exact ih _

/-- After framing every original byte for an injective namespace, forgetting
only the challenger's own history recovers the ordinary public client's
output law. The client can return its own exact logical signing log. -/
theorem native_route_original (encode : ByteArray ↪ ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs virtual : Logs honest) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (Prod.fst <$> run keys (simulateQ (translatePort encode) P) logs) (fun _ => none) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (Prod.fst <$> run keys P virtual) (fun _ => none) := by
  rw [← ReplayTable.embedProgram_uniform_run encode (Prod.fst <$> run keys P virtual)]
  apply rawRun_eq_of_fixed
  intro sha
  rw [fixed_embed,simulateQ_map,simulateQ_map]
  exact output_route encode sha keys P logs virtual

theorem native_route_fromCache (encode : ByteArray ↪ ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs virtual : Logs honest) (initial : SharedShaXmd.Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (Prod.fst <$> run keys (simulateQ (translatePort encode) P) logs) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (Prod.fst <$> run keys P virtual)
        (ReplayTable.pullback encode initial) := by
  let Q := Prod.fst <$> run keys P virtual
  have law := congrArg (fun q => Prod.fst <$> q)
    (ReplayTable.embedProgram_run_state encode (fun _ => $ᵗ BindingDigest) Q initial)
  have project : Signing.Table.run (fun _ => $ᵗ BindingDigest) (ReplayTable.embedProgram encode Q) initial =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) Q (ReplayTable.pullback encode initial) := by
    simpa only [Signing.Table.run,Functor.map_map,Function.comp_def] using law
  rw [← project]
  apply rawRun_eq_of_fixed
  intro sha
  rw [fixed_embed,simulateQ_map]
  exact output_route encode sha keys P logs virtual |>.trans (simulateQ_map _ _ _).symm

/-- An original followed by arbitrary digest-aware replay work is scored
on the genuine unframed original output distribution in an initially empty
physical SHA experiment. The SHAKE cache and original physical log may
already hold a supplied fixed history. -/
theorem afterWallet_base_original (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest)
    (next : ((A × WalletLog honest) × Rewinding.fixedTape.World × LocalShakeCache) → OracleComp (Requests honest) B) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      ((fun z => z.1.1.1) <$> run keys (compiled (afterWallet (replayAddress 0) P shake next) (fun _ => none)) logs) (fun _ => none) =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest) ((fun z => z.1.1) <$> run keys (localRun P shake) logs) (fun _ => none) := by
  refine (afterWallet_original_lazy (replayAddress 0) keys P shake logs (fun _ => none) next).trans ?_
  let encode : ByteArray ↪ ByteArray := ReplayTable.baseTag.trans ReplayTable.addressMap
  have law := (native_route_original encode keys (localRun P shake) logs logs).map Prod.fst
  have framed : (encode : ByteArray → ByteArray) = replayAddress 0 := rfl
  rw [framed] at law
  simpa only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map,Function.comp_apply] using law

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
