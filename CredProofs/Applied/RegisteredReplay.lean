import CredProofs.Applied.AppliedReplay
import CredProofs.Security.Concrete.BbsScoring

/-! App. D. Actual compatible pairs for the public three-role service. No credential challenges are collected on behalf of the prover. -/
namespace CredProofs.Applied.RegisteredReplay
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section
open Registration Triad PublicSlots PublicScore
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] (s : Inputs K N D G B F Sig X)
  {q : Nat} (d : Slots.Client (Query K N D G F) K S T N (Packet K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6))
local notation "g" => Slots.game (protocol s) d pre (draw N) (oracle K N D G F)
local notation "e" => Slots.reader (protocol s) d pre (draw N) (oracle K N D G F) (issuer s) (localTest s)

theorem layout (bound : Nat) (base : ∀ z, possible pre z →
    Replay.cover bound (fun a => (z.table a).isSome) ∧
    ∀ l ∈ z.entitled, (protocol s).issued z.issuer l) :
    @Replay.layout _ _ _ (g) inferInstance enum ⟨bound,3,1,ell⟩ :=
  TagLayout.layout (protocol s) d pre (draw N) (oracle K N D G F) bound 3
    (by decide) (atoms N) rfl base owner index (tags s)

theorem bound (u : Nat) (base : ∀ z, possible pre z →
    Replay.cover u (fun a => (z.table a).isSome) ∧
    ∀ l ∈ z.entitled, (protocol s).issued z.issuer l)
    (auth : credential s) :
    let sh := ReplayOrder.shuffle
    sameLaw (Prod.fst <$> (g).trials sh) (g).original ∧
    (g).unsupported ≤ (g).miss (e) sh ∧
    (g).miss (e) sh ≤ ((u * 3 : Nat) : Cost) / Fintype.card N +
      ((q+3 : Nat) : Cost) * ((ell : Cost)/Fintype.card Word) +
        probability ((g).trials sh) (e).issuerEvent + probability ((g).trials sh) (e).localEvent ∧
    mean ((g).trials sh) (g).executions ≤ ((q+4 : Nat) : Cost) := by
  intro sh
  have lay := layout s d pre u base
  have faith := @AppliedReplay.faithful _ _ _ (g) inferInstance enum _ lay
  have res := PublicSlots.complete s d pre (draw N) sh auth
  obtain ⟨same,_,_,lower,upper,effort⟩ := @Recovery.entries _ _ _ (g) inferInstance enum
    false true u q ell sh (e) rfl rfl lay faith ReplayOrder.law res
  refine ⟨same,lower,upper,effort.trans_eq ?_⟩
  change 1 + ((q+3 : Nat) : Cost) = (((q+3)+1 : Nat) : Cost)
  rw [Nat.cast_add (q+3) 1, Nat.cast_one,add_comm]

end

end CredProofs.Applied.RegisteredReplay
