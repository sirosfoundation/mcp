import CredProofs.Security.Concrete.PublicPost
import CredProofs.Security.Concrete.PublicGame
import CredProofs.Security.Concrete.Delivery

/-! §VII.B. The signing challenger supplies the issuer image and table.
    The public replay returns its nonce, original run and unscored report. -/
namespace CredProofs.Security.Concrete.PublicSend
open OracleComp Schemes Primitives Model Schemes.Honest
open Concrete.Triad Concrete.Registration Concrete.Scalars
open Concrete.PublicServiceData

noncomputable section
variable {G K N D B F Sig X S T Out Key Aux : Type}
  [AddCommGroup G] [Module Fr G] [Fintype N] [Nonempty N]
  (s : Inputs K N D G B F Sig X) (b : Counts)

def submit (encode : PublicScore.Report Sig X → Out)
    (d : Slots.Client (Query K N D G F) K S T N (Packet K N D G B) b.post)
    (pk : K) (state : S) (table : Cache K N D G F) :=
  PublicPost.submit Vector6 (address s) (fun z => z.header.nonce)
    (PublicSlots.checks s) (PublicSlots.extract s) (fun _ z => encode (PublicScore.output z))
    d (draw N) (oracle K N D G F) ReplayOrder.shuffle pk state table

theorem installed (a : PublicServiceData.Data s Key Aux Out) (keys : Law Key) (p : Profile)
    (c : Controller s S T b.post) (pk : K) (state : S) (t : Cache K N D G F) :
    Delivery.send (PublicGame.installation s a keys p b c) ReplayOrder.shuffle pk state t =
      submit s b a.toOut c.client pk state t := rfl
end
end CredProofs.Security.Concrete.PublicSend
