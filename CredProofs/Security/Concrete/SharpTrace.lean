import CredProofs.Security.Concrete.SharpNotice
import CredProofs.Security.Concrete.SharpSlots

/-! §VII.C. The public notice contains all four reply words. A collector and the verifier read the same persistent cache. The copy filter excludes the bare packet even if a nonce changes. -/
namespace CredProofs.Security.Concrete.SharpTrace
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)

abbrev Notice (G N D : Type) := Option (Packet G N D × Words) × Option Bool

structure Bare (G : Type) where
  disclosed : Fr
  commitments : Fin 2 → G
  body : Body G
  holder : Fr × Fr
  validity : Fr × Keyed.Response Fr 2
  family : Proof G

def bare (p : Packet G N D) : Bare G :=
  ⟨p.header.disclosed,p.header.commitments,p.body,p.holder,p.validity,p.family⟩

def released (a : Notice G N D) : Option (Bare G) :=
  a.1.map (fun x => bare x.1)

def finish (x : Fr) (n : N) (z : SharpDisplay.Visible G N D) :
    Law (Notice G N D × Cache G N D) := do
  match z.1 with
  | none => pure ((none,none),z.2)
  | some p =>
    let (w,t) ← Four.read (oracle G N D) (address s p) z.2
    let (b,u) ← verify s x n p t
    pure ((some (p,w),some b),u)

theorem reads (x : Fr) (n : N) (p : Packet G N D) (t : Cache G N D) (w : Words)
    (ok : accepts s x n p w) (hit : ∀ i, t (address s p i) = some (w i)) :
    finish s x n (some p,t) = pure ((some (p,w),some true),t) := by
  simp only [finish,Four.cached (oracle G N D) hit,pure_bind,SharpFrame.again s x n p t ⟨w,ok,hit⟩]

def live (k : Frˣ) (q : G × Vector6) (secret : Fr) (sig : G × Fr) (n : N) (t : Cache G N D) :=
  SharpDisplay.display s (k.val • s.U) q secret sig n t >>= finish s k.val n

def forget (z : Notice G N D × Cache G N D) : SharpNotice.Notice G N D × Cache G N D :=
  ((z.1.1.map Prod.fst,z.1.2),z.2)

theorem projection [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (u : Cache G N D) (ok : Owners.usable s.scope s.base s.z m)
    (hu : s.U ≠ 0) (distinct : s.U ≠ s.H)
    (nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0)
    (signed : possible (Keyed.issue (draw Fr) s.B s.Y k.val (secret • s.H) m) (some sig)) :
    forget <$> live s k (secret • s.H,m) secret sig n u =
      SharpNotice.showAt s k (secret • s.H,m) secret sig n u := by
  simp only [live,SharpNotice.showAt,map_bind]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨_|p,v⟩ h
  · simp [finish,forget]
  obtain ⟨_,w,yes,hit⟩ := SharpDisplay.release s k m secret sig n u v p ok hu distinct nz signed h
  simp only [reads s k.val n p v w yes hit,SharpFrame.again s k.val n p v ⟨w,yes,hit⟩,
    pure_bind,map_pure]
  rfl

end

end CredProofs.Security.Concrete.SharpTrace
