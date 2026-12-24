import CredProofs.Security.Concrete.TransferTable
import CredProofs.Security.Concrete.PsTape
import CredProofs.Security.Concrete.CoinProjection

/-! App. E.B. Recompute the PS digest, supply a fresh credential part and write only the words in the selected public profile. -/
namespace CredProofs.Security.Concrete.PsBoard
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.PsPort Concrete.PsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)
open Concrete.TransferTable
abbrev Board (G H T N D : Type) := Cache (Key H) N D G (First T G)
abbrev FamilyKey (G H T N D : Type) := Query (Key H) N D G (First T G)
abbrev Wire (G H N D : Type) := Submitted (Key H) N D G (Body G)
abbrev Real (G H T N D : Type) := Return (Key H) N D G (Body G) (First T G)
abbrev PacketView (G H T N D : Type) := Seen (Key H) N D G (Body G) (First T G)
abbrev Public (G H : Type) := Key H × Fr × G
abbrev Witness (G : Type) := Vector6 × (G × G)

variable (g : Public G H) (n : N) (t : Board G H T N D) (x : Witness G)
local notation "reg" => PsPort.inputs s
local notation "orc" => oracle (Key H) N D G (First T G)

def publish (pk : Key H) (m : Vector6) : Public G H :=
  (pk,m 0,hide pm (Pseudonym.nym s.z s.scope m))

def eligible (g : Public G H) (x : Witness G) : Prop :=
  ∃ k : PSKeys, g = publish s pm (key s k) x.1 ∧ Owners.usable s.scope s.base s.z x.1 ∧
    Relations.psCheck (pairing s) s.bp (key s k) x.1 x.2 ∧ x.2.2 = exponent k x.1 • x.2.1

def digest (C : Fin 2 → G) := s.hash g.1 n g.2.1 C
def frame (d : D) (a : Retained G pm) : Header (Key H) N D G :=
  ⟨g.1,n,d,g.2.1,a.commitments⟩

def resample (d : D) (a : Retained G pm) (w : Word) (v : Core) : Wire G H N D :=
  (⟨frame pm g n d a,PsTape.fresh s.h (decode w) v,Kept.restore pm g.2.2 a⟩,replies pm a w)

def extend (d : D) (a : Retained G pm) := do
  let w ← word
  let v ← draw Core
  let p := resample s pm g n d a w v
  pure (p,row (reg) pm p)

/-- The old issuer, its comparison pair and the private record are absent. -/
def model (g : Public G H) (_ : N) :=
  frontLaw (dummy s.toSetup pm g.2.2)

def trial (v : PsReply.Coins) (w : Words) : Wire G H N D :=
  strip pm (play s g.1 x.1 x.2 n v (decode ∘ w)) w

def ask (v : PsReply.Coins) :=
  address (reg) (play s g.1 x.1 x.2 n v 0)

def requests (v : PsReply.Coins) := (cells pm (ask s g n x v) 0).map Prod.fst

theorem alignment (v : PsReply.Coins) (w : Words) (h : eligible s pm g x) :
    row (reg) pm (trial s pm g n x v w) = cells pm (ask s g n x v) w := by
  obtain ⟨k,rfl,ok,auth,sign⟩ := h
  have align := (PsReply.valid s x.1 x.2 n v k ok auth sign).1 w
  unfold trial
  rw [row_strip]
  exact congrArg (fun a => cells pm a w) align

theorem matching (v : PsReply.Coins) (w : Words) (h : eligible s pm g x) :
    keys (reg) pm (trial s pm g n x v w) = requests s pm g n x v := by
  rw [keys,alignment s pm g n x v w h,requests]
  cases pm <;> rfl

def active (pm : Bool) (i : Fin 3) := i = 2 → pm = true
def relevant (g : Public G H) (n : N) (d : D) (a : FamilyKey G H T N D) : Prop :=
  ∃ p : Wire G H N D, p.1.header.context = g.1 ∧ p.1.header.nonce = n ∧
    p.1.header.digest = d ∧ p.1.header.disclosed = g.2.1 ∧ a ∈ keys (reg) pm p

theorem scope (d : D) (a : Retained G pm) (z : Wire G H N D × List (FamilyKey G H T N D × Word))
    (seen : possible (extend s pm g n d a) z) :
    ∀ cell ∈ z.2, relevant s pm g n d cell.1 := by
  simp only [possible,extend,mem_support_bind_iff,mem_support_pure_iff] at seen
  obtain ⟨w,_,v,_,rfl⟩ := seen
  intro b hb
  exact ⟨resample s pm g n d a w v,rfl,rfl,rfl,rfl,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

end

end CredProofs.Security.Concrete.PsBoard
