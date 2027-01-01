import CredProofs.Applied.Extension.TwoDates

/-! Drop only log membership in the score of the very same two-interval
trial. Both numerical corollaries use the earlier logged results.
The independent opening-to-opening implication is ReplayExtension.openingTransfer. -/
namespace CredProofs.BirthWindow
open Security.Concrete Applied
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
open ReplayApplications
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) (l : Nat) {q : Nat}

open WideWords ReplayOrder Lemmas.Probability.Bind
variable [enum : Fintype N] [Nonempty N]
  (d : Slots.Client (Query K N D G F) K S T N (Show K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (u : Nat)
local notation "oracleA" => ReplayKit.oracle (Query K N D G F)
local notation "game3" => (Slots.game (full s l) d pre (draw N) (oracleA))
local notation "tr" => (Replay.trials (game3) shuffle)
local notation "link" => (ReplayExtension.clash (adapt (full s l)) (program d) pre (draw N)
  (oracleA) (conflict s))
variable (auth : PublicSlots.credential s)


def openEstimate : Prop :=
  probability tr (ReplayExtension.failure (adapt (full s l)) (program d) pre (draw N)
    (oracleA) (fun _ _ _ => True)) ≤ earlier s d pre u auth +
    OverlapReuse.charge q u (Fintype.card N) + probability tr link

theorem included (joint : result s l d pre u auth) :
    openEstimate s l d pre u auth := by
  refine le_trans ?_ joint.2.2.1
  change _ ≤ probability tr (ReplayExtension.failure (adapt (full s l)) (program d) pre
    (draw N) (oracleA) (fun _ log m => m ∈ log))
  apply prob_mono
  rintro z _ ⟨accepted,miss⟩
  refine ⟨accepted,?_⟩
  rintro ⟨r,out,m,_,ok⟩
  exact miss ⟨r,out,m,trivial,ok⟩

open SignedPrefix IssuePrefix
variable {J C : Type} (src : Source J K Vector6 C) (ok : K → Vector6 → Bool) (cap : Nat)
  (b : Plan (Query K N D G F) K Vector6 C S)
local notation "rule" => (publicRule false ok)
local notation "start" => (IssuePrefix.first (guarded src (rule)) u cap b)


def issuedOpening : Prop :=
  openEstimate s l d (start) u auth

theorem forgetMembership (joint : issuedConclusion s l d u auth src ok cap b) :
    issuedOpening s l d u auth src ok cap b :=
  included s l d (start) u auth joint.2

end
end CredProofs.BirthWindow

namespace CredProofs.BirthWindow
open Schemes Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Applied IssuePrefix
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]

theorem psOpening (cfg : PsPort.Config G H V N D) (base : cfg.signBase ≠ 0)
    (ok : PsPort.Key H → Vector6 → Bool) (l : Nat) (pos : 0 < l) (maxDate : l ≤ 40176) (u cap : Nat)
    (b : Plan (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (Show (PsPort.Key H) N D G (PsPort.Body G)) q) :
    issuedOpening (PsPort.inputs cfg) l d u (PsRead.credential cfg)
      (SignedPrefix.psIssuer cfg) ok cap b :=
  forgetMembership _ _ _ _ _ _ _ _ _ (ps cfg base ok l pos maxDate u cap b d)

theorem bbsOpening [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (ok : H → Vector6 → Bool) (l : Nat) (pos : 0 < l) (maxDate : l ≤ 40176) (u cap : Nat)
    (b : Plan (Triad.Query H N D G (BbsPort.First G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (Show H N D G (BbsPort.Body G)) q) :
    issuedOpening (BbsPort.inputs cfg) l d u (BbsRead.credential cfg)
      (SignedPrefix.bbsIssuer cfg) ok cap b :=
  forgetMembership _ _ _ _ _ _ _ _ _ (bbs cfg ok l pos maxDate u cap b d)

end
end CredProofs.BirthWindow
