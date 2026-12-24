import CredProofs.Security.Concrete.PublicPost
import CredProofs.Applied.AppliedReplay
import CredProofs.Security.Concrete.VisibleReplay
import CredProofs.Security.Concrete.SharpGame

/-! App. D.E. The public reporter has the same expected execution budget even when it cannot decide the private centre test. -/
namespace CredProofs.Applied.PublicRuns
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

open SharpFrame SharpGame
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [enum : Fintype N] [Nonempty N] (s : Config G N D)
    (b : Counts) (c : Controller s S T b.post)

theorem publicRuns (prior : Law (Prior G N D S)) (pk : G) (v : S) (t : Cache G N D)
    (finite : Oracle.consistent t) :
    let game := VisibleReplay.visible (built s b c prior) pk v t
    mean (game.trials ReplayOrder.shuffle) game.executions ≤ ((b.post+9 : Nat) : Cost) := by
  intro game
  let xs := finite.toFinset.toList
  let start : Law (Prior G N D S) := pure ⟨pk,v,t,[]⟩
  have lay : @Replay.layout _ _ _ game inferInstance enum ⟨xs.length,1,1,ell⟩ := by
    let publicSlots := PublicPost.port (SharpAudit.Row G) (address s) (fun z => z.header.nonce)
      (SharpSlots.verifyAt s) SharpSlots.extract
    refine TagLayout.layout publicSlots (Collected.complete c.client (address s)) start (draw N)
      (oracle G N D) xs.length 1 le_rfl (atoms N) rfl ?_ TagLayout.owner TagLayout.index (TagLayout.tags s)
    intro z hz
    rw [eq_of_mem_support_pure _ hz]
    refine ⟨⟨xs,le_rfl,?_⟩,by simp⟩
    intro a ha
    exact Finset.mem_toList.mpr (finite.mem_toFinset.mpr ha)
  have f := @AppliedReplay.faithful _ _ _ game inferInstance enum _ lay
  have cost := @Theory.Oracle.Partners.effort _ _ _ game inferInstance enum _ ReplayOrder.shuffle lay f ReplayOrder.law
  rw [one_mul,add_comm,← Nat.cast_one,← Nat.cast_add] at cost
  exact cost
end

end CredProofs.Applied.PublicRuns
