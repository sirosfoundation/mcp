import CredProofs.Security.Issuer.BbsRegistration
import CredProofs.Security.Issuer.KeyedRegistration
import Audit.Sanity.Issuers
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives CredProofs.Schemes
open OracleComp
noncomputable section
namespace Sanity.Rows
set_option maxHeartbeats 2600000
namespace Public
open Draw (K fieldDraw m)
def Y : Fin 6 → K := fun i => if i = 0 then 1 else 0
def reg : Provider Kˣ K K Unit (K × K) (K × K) :=
  .bbs id fieldDraw 1 (fun a b : K => a*b) 1 0 Y (fun _ => 0) id m (fun w => w 3)
    (fun _ => .inl (0,0,0))

theorem installed : reg.Decomposes :=
  Security.Issuer.BbsRegistration.realized id Draw.fieldDraw 1
    (fun a b : Draw.K => a*b) 1 0 Y (fun _ => 0) id Draw.m (fun w => w 3)
    (fun _ : Unit => .inl (0,0,0))

-- POS Schemes.Provider.bbsDecomposes
example : reg.Decomposes := installed

end Public
namespace Registered
abbrev F := ZMod 2
abbrev G := F × F
def U : G := (1,0)
def H : G := (0,1)
def field : Law F := ProbComp.uniformFin 1
def zeroVec : Fin 6 → F := fun _ => 0
def reg : Provider Fˣ G Unit Unit (G × F) Unit :=
  .sharp id field U H 0 (fun _ => 0) U H id (fun _ => (H,zeroVec))
    (fun _ => ⟨none,[],none⟩)

theorem installed : reg.Decomposes :=
  Security.Issuer.KeyedRegistration.realized id field U H 0 (fun _ => 0) U H id
    (fun _ : Unit => (H,zeroVec)) (fun _ : Unit => ⟨none,[],none⟩)

-- POS Schemes.Provider.sharpDecomposes
example : reg.Decomposes := installed

end Registered
end Sanity.Rows
