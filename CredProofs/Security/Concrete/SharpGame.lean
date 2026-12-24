import CredProofs.Security.Concrete.SharpTrace
import CredProofs.Security.Concrete.Repack
import CredProofs.Security.Concrete.ReadyService
import CredProofs.Security.Concrete.Collected
import CredProofs.Security.Concrete.ReplayOrder

/-! §VII.C. One fixed controller, an independent holder per reservation or a shared holder across slots. Public clients are chosen before the issuer draw. -/
namespace CredProofs.Security.Concrete.SharpGame
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers
open Concrete.SharpLinear
open Concrete.SharpCore
open Model Concrete.SharpAudit
open Concrete.SharpSlots Concrete.HolderService
variable [DecidableEq G] [Fintype N] [Nonempty N] {S T : Type}

abbrev Full (G N D : Type) := N × Packet G N D
abbrev Public (G N D : Type) := G → Row G → N → Cache G N D →
  Law (SharpTrace.Notice G N D × Cache G N D)

def base (slots : Nat) :=
  live (oracle G N D) s.U s.H s.B s.Y s.g s.h s.z s.scope s.base 1
    (SharpTrace.live s 1) slots

def port (slots holders : Nat) : Multiple.Port (base s slots) (Full G N D) :=
  MultipleLive.port (oracle G N D) s.U s.H s.B s.Y s.g s.h s.z s.scope s.base 1
    (SharpTrace.live s 1) (fun z => address s z.2) slots holders

structure Controller (S T : Type) (q : Nat) where
  slots : Nat
  holders : Nat
  depth : Nat
  single : G → (base s slots).Strategy S depth
  multiple : G → Multiple.Program (base s slots) (port s slots holders) S depth
  halt : S
  client : Slots.Client (Query G N D) G S T N (Packet G N D) q

abbrev Prior (G N D S : Type) := Phase (Query G N D) Word G S (Row G)
abbrev Paid (G : Type) := Receipt Frˣ (Row G) (Residuals.Returned Fr G)
variable (p : Profile) (b : Counts) (c : Controller s S T b.post)
  (sim : Public G N D)

def built (pre : Law (Prior G N D S)) :=
  Slots.game (protocol s) (Collected.complete c.client (address s)) pre (draw N) (oracle G N D)

def read (pre : Law (Prior G N D S)) : (built s b c pre).Reader :=
  Slots.reader (protocol s) (Collected.complete c.client (address s)) pre (draw N) (oracle G N D)
    (issuer s) (fun _ _ _ _ => False)

def program (pre : Law (Prior G N D S)) (fees : Law (Paid G)) :
    Installation (built s b c pre) where
  Key := Frˣ
  Aux := Unit
  Bare := SharpTrace.Bare G
  Out := Residuals.Returned Fr G
  keys := draw Frˣ
  base := base s c.slots
  registration := sharp (G:=G) s.U s.H s.B s.Y s.g s.h
  admission _ := allowed s.B s.Y s.z s.scope s.base
  showAt := SharpTrace.live s
  row := id
  depth := c.depth
  plan := c.single
  port := port s c.slots c.holders
  controller := c.multiple
  judge k := judge s k.val
  halted := c.halt
  nonce := id
  strip := SharpTrace.bare
  released := SharpTrace.released
  request := id
  notice k _ := sim k
  count _ _ _ t := {a | (t a).isSome}.ncard
  report _ _ z siblings := (Slots.compute (protocol s) (Collected.complete c.client (address s))
    pre (draw N) (oracle G N D) z siblings).map (output z.1)
  provider := fees

def earlier : Law (Prior G N D S) :=
  let raw := program s b c sim (pure ⟨s.U,c.halt,fun _ => none,[]⟩) (pure ⟨1,0,0,[],none⟩)
  Prod.fst <$> raw.prior p b

def installation : Installation (built s b c (earlier s p b c sim)) :=
  let raw := program s b c sim (earlier s p b c sim) (pure ⟨1,0,0,[],none⟩)
  program s b c sim (earlier s p b c sim) (raw.switched p b ReplayOrder.shuffle)

theorem identity : (installation s p b c sim).reporter p b ReplayOrder.shuffle := by
  let raw := program s b c sim (earlier s p b c sim) (pure ⟨1,0,0,[],none⟩)
  exact (Repack.provider raw (raw.switched p b ReplayOrder.shuffle) p b ReplayOrder.shuffle).symm

theorem attach (start : Law (Prior G N D S)) (fees : Law (Paid G)) :
    Prod.fst <$> (program s b c sim start fees).prior p b = earlier s p b c sim := by
  let raw := program s b c sim (pure ⟨s.U,c.halt,fun _ => none,[]⟩) (pure ⟨1,0,0,[],none⟩)
  exact Repack.prior raw start fees p b

theorem prior : sameLaw (Prod.fst <$> (installation s p b c sim).prior p b)
    (earlier s p b c sim) := by
  let started := earlier s p b c sim
  let raw := program s b c sim started (pure ⟨1,0,0,[],none⟩)
  have same (fees : Law (Paid G)) :
      sameLaw (Prod.fst <$> (program s b c sim started fees).prior p b) (earlier s p b c sim) := by
    rw [attach]
    intro event
    rfl
  exact same (raw.switched p b ReplayOrder.shuffle)

end

end CredProofs.Security.Concrete.SharpGame
