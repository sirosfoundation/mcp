import CredProofs.Security.Concrete.Collected
import CredProofs.Security.Concrete.ReplayOrder
import CredProofs.Results.Recovery
import CredProofs.Theory.Oracle.Tape

/-! App. D. Instantiate the replay theorem on constructed experiments. Use the actual word sampler and the explicit order without replacement. -/
namespace CredProofs.Results.AppliedReplay
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

theorem faithful {A W : Type} {o : Oracle A W} (r : Replay A W o)
    [Fintype W] [Fintype r.Nonce] (b : Replay.Budget) (l : r.layout b) :
    r.faithful := by
  apply Theory.Oracle.Tape.reply_tape
  intro z hz
  obtain ⟨xs,_,hit⟩ := (l.2.2.2.1 z hz).1
  exact xs.finite_toSet.subset (fun a h => hit a h)

open SharpFrame SharpAudit
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [enum : Fintype N] [Nonempty N]
    (s : Config G N D) {q : Nat}
    (d : Slots.Client (Query G N D) G S T N (Packet G N D) q)
    (pre : Law (Phase (Query G N D) Word G S (Row G)))

theorem keyed (bound : Nat) (base : ∀ z, possible pre z →
    Replay.cover bound (fun a => (z.table a).isSome) ∧
    ∀ l ∈ z.entitled, (SharpSlots.protocol s).issued z.issuer l) :
    let full := Collected.complete d (address s)
    let game := Slots.game (SharpSlots.protocol s) full pre (draw N) (oracle G N D)
    let e := Slots.reader (SharpSlots.protocol s) full pre (draw N) (oracle G N D)
      (SharpSlots.issuer s) (fun _ _ _ _ => False)
    let sh := ReplayOrder.shuffle
    sameLaw (Prod.fst <$> game.trials sh) game.original ∧
    game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ (bound : Cost)/Fintype.card N +
      ((q+8 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
        probability (game.trials sh) e.issuerEvent ∧
    mean (game.trials sh) game.executions ≤ 1 + ((q+8 : Nat) : Cost) := by
  intro full game e sh
  have lay := TagLayout.keyed s full pre bound base
  have faith := @faithful _ _ _ game inferInstance enum _ lay
  have res := SharpSlots.complete s full pre (draw N) sh
  obtain ⟨same,_,_,lower,upper,effort⟩ := @Recovery.entries _ _ _ game inferInstance enum true true bound q ell sh e
    rfl rfl lay faith ReplayOrder.law res
  have zero : probability (game.trials sh) e.localEvent = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    rintro z _ ⟨_,_,absurd⟩
    exact absurd
  rw [zero,add_zero,ite_eq_left (rfl : true = true),Nat.mul_one] at upper
  exact ⟨same,lower,upper,effort⟩

end

end CredProofs.Results.AppliedReplay
