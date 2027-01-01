import CredProofs.Applied.Extension.Window

/-! The two DATE reads use the original public address alphabet. Every
prover query is retained by the projected two-role client. -/
namespace CredProofs.BirthWindow
open Security.Concrete Applied
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
open ReplayApplications
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) (l : Nat) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2
local notation "Out" => PublicDate.Evidence Sig X × DateOnly.Output

def forget (p : Show K N D G B) : Old := p.1
open WideWords ReplayOrder Lemmas.Probability.Bind
variable [enum : Fintype N] [Nonempty N]
  (d : Slots.Client (Query K N D G F) K S T N (Show K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (u : Nat)
local notation "oracleA" => ReplayKit.oracle (Query K N D G F)
local notation "game3" => (Slots.game (full s l) d pre (draw N) (oracleA))
local notation "read3" => (Slots.reader (full s l) d pre (draw N) (oracleA)
  (fun _ _ _ _ => False) (fun _ _ => conflict s))
local notation "game2" => (Slots.game (RouteB.date s) (Route.project forget d) pre (draw N) (oracleA))
local notation "tr" => (Replay.trials (game3) shuffle)
local notation "link" => (ReplayExtension.clash (adapt (full s l)) (program d) pre (draw N)
  (oracleA) (conflict s))
variable (auth : PublicSlots.credential s)
local notation "priorPort" => (AnswerPacket.declared (PublicDate.install s auth))
local notation "oldRead" => (ReplayKit.read (priorPort) (Route.project forget d) pre)

def earlier : Cost :=
  ((u*2 : Nat) : Cost) / Fintype.card N +
    ((q+2 : Nat) : Cost) * ((ell : Cost) / Fintype.card Word) +
    probability ((game2).trials shuffle) (oldRead).issuerEvent +
    probability ((game2).trials shuffle) (oldRead).localEvent

def result : Prop :=
  (∀ k m p r, (full s l).explains k m p r → l ≤ (m 1).val ∧ (m 1).val ≤ 40176) ∧
  (game3).miss (read3) shuffle ≤ (game2).miss (oldRead) shuffle +
    OverlapReuse.charge q u (Fintype.card N) + probability tr link ∧
  (game3).miss (read3) shuffle ≤ earlier s d pre u auth +
    OverlapReuse.charge q u (Fintype.card N) + probability tr link ∧
  mean tr (game3).executions ≤ ((q+4 : Nat) : Cost)

theorem applyEarlier (pos : 0 < l) (maxDate : l ≤ 40176)
    (base : ReplayKit.prior (PublicDate.install s auth) pre u)
    (previous : Applied.EntryCost.guarantee (priorPort) (Route.project forget d) pre u 2) :
    result s l d pre u auth := by
  have lay : @Replay.layout _ _ _ (game3) inferInstance enum ⟨u,1,1,ell⟩ :=
    TagLayout.layout (full s l) d pre (draw N) (oracleA) u 1 le_rfl (atoms N)
      rfl base Triad.owner index (tags s l pos)
  obtain ⟨miss,runs⟩ := ReplayExtension.priced (adapt (full s l)) (adapt (RouteB.date s))
    Prod.fst (program d) pre (draw N) (oracleA) ⟨u,1,1,ell⟩ shuffle (retains s l)
    (conflict s) (attaches s l) (fun _ log m => m ∈ log) lay ReplayOrder.law
  have cost : ReplayExtension.price q 2 ⟨u,1,1,ell⟩ (Fintype.card N) (Fintype.card Word) =
      OverlapReuse.charge q u (Fintype.card N) := by
    change ((u * 1 : Nat) : Cost) / Fintype.card N +
      ((1 * (q+3) : Nat) : Cost) * ((ell : Cost) / Fintype.card Word) = _
    rw [Nat.mul_one,Nat.one_mul]
    rfl
  rw [cost] at miss
  have bound : (game2).miss (oldRead) shuffle ≤ earlier s d pre u auth := previous.2.2.2.1
  refine ⟨window s l maxDate,miss,le_trans miss (add_le_add (add_le_add bound le_rfl) le_rfl),?_⟩
  refine runs.trans_eq ?_
  change 1 + ((1 * (q+3) : Nat) : Cost) = ((q+3+1 : Nat) : Cost)
  rw [Nat.one_mul,Nat.cast_add (q+3) 1,Nat.cast_one,add_comm]

open SignedPrefix IssuePrefix
variable {J C : Type} (src : Source J K Vector6 C) (ok : K → Vector6 → Bool) (cap : Nat)
  (b : Plan (Query K N D G F) K Vector6 C S)
local notation "rule" => (publicRule false ok)
local notation "start" => (IssuePrefix.first (guarded src (rule)) u cap b)

def issuedConclusion : Prop :=
  Applied.SignedEntries.limits (PublicDate.install s auth) src (rule) u cap b ∧
  result s l d (start) u auth

theorem issued (pos : 0 < l) (maxDate : l ≤ 40176)
    (valid : honest (PublicDate.install s auth) src)
    (previous : Applied.SignedEntries.publicBound (PublicDate.install s auth)
      src (rule) u cap b (Route.project forget d)) :
    issuedConclusion s l d u auth src ok cap b :=
  ⟨previous.1,applyEarlier s l d (start) u auth pos maxDate
    (Applied.SignedEntries.paid _ src (rule) u cap b valid).2 previous.2⟩

end
end CredProofs.BirthWindow

namespace CredProofs.BirthWindow
open Schemes Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Applied IssuePrefix
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]

theorem ps (cfg : PsPort.Config G H V N D) (base : cfg.signBase ≠ 0)
    (ok : PsPort.Key H → Vector6 → Bool) (l : Nat) (pos : 0 < l) (maxDate : l ≤ 40176) (u cap : Nat)
    (b : Plan (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (Show (PsPort.Key H) N D G (PsPort.Body G)) q) :
    issuedConclusion (PsPort.inputs cfg) l d u (PsRead.credential cfg)
      (SignedPrefix.psIssuer cfg) ok cap b :=
  issued _ l d u _ _ ok cap b pos maxDate (SignedPrefix.psValid cfg base)
    (SignedDate.ps cfg base ok u cap b (Route.project forget d))

theorem bbs [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (ok : H → Vector6 → Bool) (l : Nat) (pos : 0 < l) (maxDate : l ≤ 40176) (u cap : Nat)
    (b : Plan (Triad.Query H N D G (BbsPort.First G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (Show H N D G (BbsPort.Body G)) q) :
    issuedConclusion (BbsPort.inputs cfg) l d u (BbsRead.credential cfg)
      (SignedPrefix.bbsIssuer cfg) ok cap b :=
  issued _ l d u _ _ ok cap b pos maxDate (SignedPrefix.bbsValid cfg)
    (SignedDate.bbs cfg ok u cap b (Route.project forget d))

end
end CredProofs.BirthWindow
