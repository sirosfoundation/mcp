import CredProofs.Security.Holders.Paid
import CredProofs.Security.Issuer.History

/-! §VII.C. Identify the actual controller, including all verification and signing charges. -/
namespace CredProofs.Security.Issuer.Multiple
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Holders Holders.Batch Schemes.Multiple
abbrev Q := game.Nonce × game.Packet

def access : Access x.base := ⟨x.admission (x.publish k),x.issue k,x.showAt k⟩
def sim (a : x.Aux) : x.base.Simulation :=
  ⟨fun _ => x.registration.ready,x.notice (x.publish k) a⟩
def joint (a : Option x.Aux) :=
  execute x.base x.port (access x k) b (x.judge k) (a.map (sim x k)) x.depth
    (start x.base x.port) (x.controller (x.publish k))
def drop (z : ProgramResult x.base x.port game.State) := (z.1,z.2.journal)
theorem run (a : Option x.Aux) :
    x.run .multiple b k a = (fun z => (drop x z,z.2.checks)) <$> joint x b k a := by
  simp only [Installation.run,ite_true,bind_pure_comp]
  rfl

theorem limits (a : x.Aux) : Stage.paid x .multiple b k a := by
  intro z hz
  rw [run x b k,possible,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  have inv : Funding.within x.base x.port (access x k) b (start x.base x.port) := by
    simp [Funding.within,start,Service.start,Funding.inactive]
  obtain ⟨calls,tests,log⟩ := Paid.terminal x.base x.port (access x k) b (x.judge k)
    (sim x k a) inv rfl x.depth (x.controller (x.publish k)) y hy
  exact ⟨by simpa [drop,Profile.extraCall,Profile.signing,Profile.multiple] using calls,tests,log⟩
end

end CredProofs.Security.Issuer.Multiple
