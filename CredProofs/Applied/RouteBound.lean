import CredProofs.Applied.RouteCost
import CredProofs.Applied.SignedEntries

/-! The projected reader is exactly the declared DATE reader. Both charges are on unfiltered trials. -/
namespace CredProofs.Applied.OverlapReuse
open Security.Concrete Applied.RouteB
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "New" => Submitted K N D G B
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2
open WideWords ReplayOrder Lemmas.Probability.Bind
variable [enum : Fintype N] [Nonempty N]
  (d : Slots.Client (Query K N D G F) K S T N (Submitted K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (u : Nat)
local notation "oracleA" => ReplayKit.oracle (Query K N D G F)
local notation "game3" => (Slots.game (full s) d pre (draw N) (oracleA))
local notation "read3" => (reader s d pre (draw N) (oracleA))
local notation "game2" => (Slots.game (date s) (Route.project dropPM d) pre (draw N) (oracleA))
local notation "tr" => (Replay.trials (game3) shuffle)
local notation "link" => (badLink s d pre (draw N) (oracleA))
local notation "lost" => (badPM s d pre (draw N) (oracleA))

variable (auth : PublicSlots.credential s)
local notation "priorPort" => (AnswerPacket.declared (PublicDate.install s auth))
local notation "oldRead" => (ReplayKit.read (priorPort) (Route.project dropPM d) pre)

def earlierBound : Cost :=
  ((u*2 : Nat) : Cost) / Fintype.card N +
    ((q+2 : Nat) : Cost) * ((ell : Cost) / Fintype.card Word) +
    probability ((game2).trials shuffle) (oldRead).issuerEvent +
    probability ((game2).trials shuffle) (oldRead).localEvent

def conclusion : Prop :=
  resources s d pre u ∧
  (game3).miss (read3) shuffle ≤ (game2).miss (oldRead) shuffle +
    probability tr lost + probability tr link ∧
  (game3).miss (read3) shuffle ≤ earlierBound s d pre u auth +
    charge q u (Fintype.card N) + probability tr link ∧
  probability tr (failure s d pre (draw N) (oracleA) (fun _ _ _ => True)) ≤
    earlierBound s d pre u auth + charge q u (Fintype.card N) + probability tr link

theorem reuse (base : ReplayKit.prior (PublicDate.install s auth) pre u)
    (previous : Applied.EntryCost.guarantee (priorPort) (Route.project dropPM d) pre u 2) :
    conclusion s d pre u auth := by
  have limits := metrics s d pre u base
  have cost : probability tr lost ≤ charge q u (Fintype.card N) := limits.2.2.2.2
  have bound : (game2).miss (oldRead) shuffle ≤ earlierBound s d pre u auth := previous.2.2.2.1
  have transfer := loggedTransfer s d pre (draw N) (oracleA) shuffle
    (priorPort).issuer (priorPort).localTest
  have miss := transfer.trans (add_le_add (add_le_add bound cost) le_rfl)
  refine ⟨limits,transfer,miss,le_trans ?_ miss⟩
  change _ ≤ probability tr (failure s d pre (draw N) (oracleA) (fun _ log m => m ∈ log))
  apply prob_mono
  rintro z _ ⟨acc,fail⟩
  refine ⟨acc,?_⟩
  rintro ⟨r,out,m,_,ok⟩
  exact fail ⟨r,out,m,trivial,ok⟩

open SignedPrefix IssuePrefix
variable {J C : Type} (src : Source J K Vector6 C) (ok : K → Vector6 → Bool) (cap : Nat)
  (b : Plan (Query K N D G F) K Vector6 C S)
local notation "rule" => (publicRule false (policy ok))
local notation "start" => (IssuePrefix.first (guarded src (rule)) u cap b)

def issuedConclusion : Prop :=
  Applied.SignedEntries.limits (PublicDate.install s auth) src (rule) u cap b ∧
  conclusion s d (start) u auth

theorem fromDate (valid : honest (PublicDate.install s auth) src)
    (previous : Applied.SignedEntries.publicBound (PublicDate.install s auth)
      src (rule) u cap b (Route.project dropPM d)) :
    issuedConclusion s d u auth src ok cap b :=
  ⟨previous.1,reuse s d (start) u auth
    (Applied.SignedEntries.paid _ src (rule) u cap b valid).2 previous.2⟩

end
end CredProofs.Applied.OverlapReuse
