import CredProofs.Security.Concrete.PublicServiceData
import CredProofs.Security.Concrete.Repack
import CredProofs.Security.Concrete.ReplayOrder

/-! §VII.B. The service and the provider run one fixed client at a sampled public registration. Both use the same local tests, retained table and report map. -/
namespace CredProofs.Security.Concrete.PublicGame
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicScore

open Concrete.PublicSlots
variable {Key Aux Out S T : Type}
open Concrete.PublicServiceData
variable [Fintype N] [Nonempty N] (a : PublicServiceData.Data s Key Aux Out)
  (keys : Law Key) (p : Profile) (b : Counts) (c : Controller s S T b.post)

def built (pre : Law (Prior K N D G F S)) :=
  Slots.game (protocol s) c.client pre (draw N) (oracle K N D G F)

def read (pre : Law (Prior K N D G F S)) : (built s b c pre).Reader :=
  Slots.reader (protocol s) c.client pre (draw N) (oracle K N D G F) (issuer s) (localTest s)

def program (pre : Law (Prior K N D G F S)) (fees : Law (Reported Key Out)) :
    Installation (built s b c pre) where
  Key := Key
  Out := Out
  Aux := Aux
  Bare := PublicServiceData.Bare G B
  keys := keys
  base := base s c.slots
  registration := a.reg
  admission := a.admitRow
  showAt k q _ := a.real (a.reg.publish k) q
  row := id
  depth := c.depth
  plan := c.plan
  port := port s c.slots
  controller _ := pure (stop _ _ c.halt c.depth)
  judge _ _ _ := false
  halted := c.halt
  nonce := id
  strip := strip
  released v := v.1.map (fun x => strip x.1)
  request := id
  notice pk aux m := a.simulation pk aux (m 0) (Pseudonym.nym s.z s.scope m)
  count pk _ := a.count pk
  report _ _ z siblings := (Slots.compute (protocol s) c.client pre (draw N)
    (oracle K N D G F) z siblings).map (fun e => a.toOut (output e))
  provider := fees

def seed : Law (Prior K N D G F S) := (fun k => ⟨a.reg.publish k,c.halt,fun _ => none,[]⟩) <$> keys

def emptyBill : Law (Reported Key Out) := (fun k => ⟨k,0,0,[],none⟩) <$> keys

def earlier : Law (Prior K N D G F S) :=
  Prod.fst <$> (program s a keys b c (seed s a keys b c) (emptyBill keys)).prior p b

def installation : Installation (built s b c (earlier s a keys p b c)) :=
  let pre := earlier s a keys p b c
  let raw := program s a keys b c pre (emptyBill keys)
  program s a keys b c pre (raw.switched p b ReplayOrder.shuffle)

theorem identity : (installation s a keys p b c).reporter p b ReplayOrder.shuffle := by
  let raw := program s a keys b c (earlier s a keys p b c) (emptyBill keys)
  exact (Repack.provider raw (raw.switched p b ReplayOrder.shuffle) p b ReplayOrder.shuffle).symm

theorem attach (start : Law (Prior K N D G F S)) (fees : Law (Reported Key Out)) :
    Prod.fst <$> (program s a keys b c start fees).prior p b = earlier s a keys p b c :=
  Repack.prior (program s a keys b c (seed s a keys b c) (emptyBill keys)) start fees p b

theorem prior : sameLaw (Prod.fst <$> (installation s a keys p b c).prior p b)
    (earlier s a keys p b c) := by
  let pre := earlier s a keys p b c
  let raw := program s a keys b c pre (emptyBill keys)
  have h (fees : Law (Reported Key Out)) :
      sameLaw (Prod.fst <$> (program s a keys b c pre fees).prior p b) pre := by
    rw [attach]
    intro event
    rfl
  exact h (raw.switched p b ReplayOrder.shuffle)
end

end CredProofs.Security.Concrete.PublicGame
