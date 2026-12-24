import CredProofs.Security.Concrete.FullReadback

/-! App. E.C. The optional private verdict is true on every release, using the reconstructed words even for occupied addresses. -/
namespace CredProofs.Security.Concrete.FullScore
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m
variable (u : Last G N D)
open Concrete.FullFirst
local notation "run₃" => FullFirst.program s k m secret sig n t
local notation "see₃" => FullFirst.read s k m secret sig n t
local notation "part₃" => response s k m secret sig n

open Concrete.FullJoin
local notation "show₄" => display s k m secret sig n t u

def replaceMask (v : SharpReply.Tape) (a : FullLast.Mask) : SharpReply.Tape :=
  let (ij,z,o,i,j,m₁,m₂,_) := v
  (ij,z,o,i,j,m₁,m₂,a)

theorem rebuilt (v : SharpReply.Tape) (a : FullLast.Mask) (b : Triple) (c : Word) :
    join nym₀ (part₃ v b) (FullLast.reply (witness m v) a c) =
      SharpReply.play s pk₀ m secret sig n (replaceMask v a) (decode ∘ extend b c) := rfl

variable [DecidableEq G] (ok : SharpSample.Ready s k m secret sig)
include ok

theorem passes (v : SharpReply.Tape) (f : Front3 G N D) (p : Stem G N D) (t' : Cache G N D)
    (r : PM) (u' : Last G N D)
    (h : possible (see₃ v) (f,some p,t'))
    (j : possible (FullLast.program s u f.1 nym₀ (witness m v)) (some r,u')) :
    check s k.val n (pack s nym₀ p r t' u') = true := by
  obtain ⟨early,rfl,p₀⟩ := FullReadback.stored s k m secret sig n t v f p t' ok.ok h
  have hw := supports s k m secret sig n t v _ h
  obtain ⟨a,late,r₀⟩ := FullReadback.last s u p.front.1 nym₀ _ _ _ hw j
  let w := extend (snapshot s p t') ((u' (addr4 s p.front.1 nym₀ r)).getD 0)
  have he : join nym₀ p r =
      SharpReply.play s pk₀ m secret sig n (replaceMask v a) (decode ∘ w) :=
    (congrArg₂ (join nym₀) p₀ r₀).trans (rebuilt s k m secret sig n v a _ _)
  apply (judge_iff s _ _ _).mpr
  change accepts s k.val n (join nym₀ p r) w
  rw [he]
  exact SharpReply.valid s k m secret sig n (replaceMask v a) w ok.ok ok.base ok.diff ok.nz
    ok.signed early late

theorem received (f : Front3 G N D) (p : Stem G N D) (t' : Cache G N D) (r : PM) (u' : Last G N D)
    (h : possible (show₄) ⟨f,(some p,t'),(some r,u')⟩) :
    check s k.val n (pack s nym₀ p r t' u') = true := by
  simp only [possible,display,mem_support_bind_iff] at h
  obtain ⟨v,_,⟨f',p',τ⟩,hp,h⟩ := h
  cases p' with
  | none => simp [continueWith] at h
  | some a =>
    simp only [continueWith,Option.isSome_some,ite_true,mem_support_bind_iff,
      mem_support_pure_iff,FullReport.Record.mk.injEq,Prod.mk.injEq,Option.some.injEq] at h
    obtain ⟨l,hl,rfl,⟨rfl,rfl⟩,rfl⟩ := h
    exact passes s k m secret sig n t u ok v _ _ _ _ _ hp hl

theorem honest (z : Journal G N D) (h : possible (show₄) z) :
    FullReport.report nym₀ (pack s) (check s k.val n) z =
      FullReport.report nym₀ (pack s) (fun _ => true) z := by
  rcases z with ⟨f,⟨_|p,t'⟩,⟨_|r,u'⟩⟩
  · rfl
  · rfl
  · rfl
  · simp [FullReport.report,received s k m secret sig n t u ok f p t' r u' h]
end

end CredProofs.Security.Concrete.FullScore
