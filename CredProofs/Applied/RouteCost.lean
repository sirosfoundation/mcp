import CredProofs.Applied.RouteEvents
import CredProofs.Applied.AppliedReplay

/-! Price the extra role using the actual search bound for the full three-role tape. -/
namespace CredProofs.Applied.OverlapReuse
open Security.Concrete Applied.RouteB
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "New" => Submitted K N D G B
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2
open WideWords ReplayOrder Lemmas.Probability.Bind
variable [enum : Fintype N] [Nonempty N]
  (d : Slots.Client (Query K N D G F) K S T N (Submitted K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (u : Nat)
local notation "oracleA" => ReplayKit.oracle (Query K N D G F)
local notation "game3" => (Slots.game (full s) d pre (draw N) (oracleA))
local notation "read3" => (reader s d pre (draw N) (oracleA))
local notation "game2" => (Slots.game (date s) (Route.project dropPM d) pre (draw N) (oracleA))
local notation "tr" => (Replay.trials (game3) shuffle)
local notation "link" => (badLink s d pre (draw N) (oracleA))
local notation "lost" => (badPM s d pre (draw N) (oracleA))

def charge (q u n : Nat) : Cost :=
  (u : Cost) / n + ((q+3 : Nat) : Cost) * ((ell : Cost) / Fintype.card Word)

def resources : Prop :=
  sameLaw (Prod.fst <$> tr) (game3).original ∧
  sameLaw (Prod.fst <$> Readers.experiment (game3) (read3) shuffle) (game3).original ∧
  (game3).unsupported ≤ (game3).miss (read3) shuffle ∧
  mean tr (game3).executions ≤ ((q+4 : Nat) : Cost) ∧
  probability tr lost ≤ charge q u (Fintype.card N)

theorem metrics (base : ∀ z, possible pre z →
    Replay.cover u (fun a => (z.table a).isSome) ∧
    ∀ l ∈ z.entitled, (full s).issued z.issuer l) :
    resources s d pre u := by
  have lay : @Replay.layout _ _ _ (game3) inferInstance enum ⟨u,1,1,ell⟩ :=
    TagLayout.layout (full s) d pre (draw N) (oracleA) u 1 le_rfl (atoms N)
      rfl base Triad.owner Triad.index (fun p i => Triad.tags s p.1 i)
  have faith := @Applied.AppliedReplay.faithful _ _ _ (game3) inferInstance enum _ lay
  have marginal := Theory.Oracle.Original.marginal (game3) shuffle
  refine ⟨marginal,?_,Theory.Oracle.Original.unsupported (game3) shuffle (read3),?_,?_⟩
  · simp only [Readers.experiment,Functor.map_map]
    exact marginal
  · have effort := @Theory.Oracle.Partners.effort _ _ _ (game3) inferInstance enum _ shuffle lay
      faith ReplayOrder.law
    refine effort.trans_eq ?_
    change 1 + ((1 * (q+3) : Nat) : Cost) = ((q+3+1 : Nat) : Cost)
    rw [one_mul,Nat.cast_add (q+3) 1,Nat.cast_one,add_comm]
  · have sub : probability tr lost ≤ probability tr
        (fun z => Theory.Oracle.Original.contact (game3) z ∨ Theory.Oracle.Original.absent (game3) z) := by
      apply prob_mono
      rintro z _ ⟨h,no⟩
      by_cases prior : z.1.1.1.table ((full s).key z.1.2.1 2) = none
      · exact Or.inr ⟨(2 : Fin 3),h,prior,no⟩
      · exact Or.inl ⟨_,Option.isSome_iff_ne_none.mpr prior,_,(2 : Fin 3),rfl,(h.2 (2 : Fin 3)).1⟩
    have old := @Theory.Oracle.Original.nonce _ _ _ (game3) shuffle inferInstance enum _ lay
    have fresh := @Theory.Oracle.Partners.partners _ _ _ (game3) inferInstance enum _ shuffle lay
      faith ReplayOrder.law
    refine sub.trans ((prEvent_or_le _ _ _).trans ((add_le_add old fresh).trans_eq ?_))
    change ((u * 1 : Nat) : Cost) / Fintype.card N +
      ((1 * (q+3) : Nat) : Cost) * ((ell : Cost) / Fintype.card Word) = _
    rw [Nat.mul_one,Nat.one_mul]
    rfl

end
end CredProofs.Applied.OverlapReuse
