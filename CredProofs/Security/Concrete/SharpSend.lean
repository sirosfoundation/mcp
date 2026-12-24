import CredProofs.Security.Concrete.PublicPost
import CredProofs.Security.Concrete.SharpGame
import CredProofs.Security.Concrete.Delivery

/-! §VII.C. The four collection reads and the public slot checks are
    part of the submitted law. The designated issuer test is separate. -/
namespace CredProofs.Security.Concrete.SharpSend
open OracleComp Schemes Primitives Model Schemes.Honest
open Concrete.SharpFrame Concrete.Scalars

noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [Fintype N] [Nonempty N] (s : Config G N D) (b : Counts)

def submit (d : Slots.Client (Query G N D) G S T N (Packet G N D) b.post)
    (pk : G) (state : S) (table : Cache G N D) :=
  PublicPost.submit (SharpAudit.Row G) (address s) (fun z => z.header.nonce)
    (SharpSlots.verifyAt s) SharpSlots.extract SharpAudit.output
    (Collected.complete d (address s)) (draw N) (oracle G N D)
    ReplayOrder.shuffle pk state table

theorem program [DecidableEq G] (c : SharpGame.Controller s S T b.post)
    (sim : SharpGame.Public G N D) (pre : Law (SharpGame.Prior G N D S))
    (fees : Law (SharpGame.Paid G)) (pk : G) (state : S) (t : Cache G N D) :
    Delivery.send (SharpGame.program s b c sim pre fees) ReplayOrder.shuffle pk state t =
      submit s b c.client pk state t :=
  Eq.refl (submit s b c.client pk state t)

theorem installed [DecidableEq G] (p : Profile)
    (c : SharpGame.Controller s S T b.post) (sim : SharpGame.Public G N D)
    (pk : G) (state : S) (t : Cache G N D) :
    Delivery.send (SharpGame.installation s p b c sim) ReplayOrder.shuffle pk state t =
      submit s b c.client pk state t := by
  let prior := SharpGame.earlier s p b c sim
  let raw := SharpGame.program s b c sim prior (pure ⟨1,0,0,[],none⟩)
  exact program s b c sim prior (raw.switched p b ReplayOrder.shuffle) pk state t
end
end CredProofs.Security.Concrete.SharpSend
