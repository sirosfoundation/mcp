import CredProofs.Theory.Oracle.Extension.Resources
import CredProofs.Applied.RouteBound
import CredProofs.Applied.SignedDate

/-! Definitional specialization to the frozen verifier and prover.
Only retained native facts and the attachment lemma are imported into the
structural proof. Neither old quantitative transfer is used. -/
namespace CredProofs.ReplayApplications
open CredProofs.Applied
open Security.Concrete Applied.RouteB
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "New" => Submitted K N D G B
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2


def adapt {A I R P E : Type} {m : ℕ} (a : Slots.Protocol A I R N P E m) :
    ReplayExtension.Protocol A Word I R N P E m :=
  ⟨a.issued,a.key,a.session,a.mandatory,a.check,
    fun _ => Readers.compatible (decode (F:=Fr)),a.explains,a.extract⟩

def program {A I P : Type} (a : Slots.Client A I S T N P q) :
    ReplayExtension.Program A Word I S T N P q :=
  ⟨a.coins,a.query,a.send⟩

theorem retains : ReplayExtension.Retains (adapt (full s)) (adapt (date s)) dropPM :=
  ⟨(projection s).key,(projection s).nonce,(projection s).start,
    (projection s).test,fun _ _ _ => Iff.rfl⟩

theorem attaches : ReplayExtension.Attaches (adapt (full s)) (adapt (date s))
    dropPM (disagreement s) := attach s

section
variable (d : Slots.Client (Query K N D G F) K S T N (Submitted K N D G B) q)
    (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (nonce : Law N)
    (o : Oracle (Query K N D G F) Word) (sh : Word → Law (List Word))
local notation "extG" => (Slots.game (full s) d pre nonce o)
local notation "dateG" => (Slots.game (date s) (Route.project dropPM d) pre nonce o)

theorem logged (e l : K → List Vector6 → Old → PublicDate.Evidence Sig X → Prop) :
    (extG).miss (reader s d pre nonce o) sh ≤
      (dateG).miss (Slots.reader (date s) (Route.project dropPM d) pre nonce o e l) sh +
      probability ((extG).trials sh) (badPM s d pre nonce o) +
      probability ((extG).trials sh) (badLink s d pre nonce o) :=
  ReplayExtension.loggedTransfer _ _ _ (program d) pre nonce o _ sh (retains s) (attaches s)
    (fun k l p => PublicSlots.issuer s k l p.1) (fun k l p => localTest s k l p.1) e l

theorem opening :
    probability ((extG).trials sh) (failure s d pre nonce o (fun _ _ _ => True)) ≤
      probability ((dateG).trials sh) (Route.originalBad (date s) dropPM d pre nonce o
        (test s d pre nonce o (fun _ _ _ => True))) +
      probability ((extG).trials sh) (badPM s d pre nonce o) +
      probability ((extG).trials sh) (badLink s d pre nonce o) :=
  ReplayExtension.openingTransfer _ _ _ (program d) pre nonce o _ sh (retains s) (attaches s)

end

open WideWords ReplayOrder Lemmas.Probability.Bind
open Applied Applied.OverlapReuse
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


theorem measures (base : ∀ z, possible pre z →
    Replay.cover u (fun a => (z.table a).isSome) ∧
    ∀ l ∈ z.entitled, (full s).issued z.issuer l) :
    resources s d pre u := by
  have lay : @Replay.layout _ _ _ (game3) inferInstance enum ⟨u,1,1,ell⟩ :=
    TagLayout.layout (full s) d pre (draw N) (oracleA) u 1 le_rfl (atoms N)
      rfl base Triad.owner Triad.index (fun p i => Triad.tags s p.1 i)
  obtain ⟨work,fee⟩ := ReplayExtension.resources (adapt (full s)) (program d) pre
    (draw N) (oracleA) ⟨u,1,1,ell⟩ shuffle lay ReplayOrder.law
  have marginal := Theory.Oracle.Original.marginal (game3) shuffle
  refine ⟨marginal,?_,Theory.Oracle.Original.unsupported (game3) shuffle (read3),?_,?_⟩
  · simp only [Readers.experiment,Functor.map_map]
    exact marginal
  · refine work.trans_eq ?_
    change 1 + ((1 * (q+3) : Nat) : Cost) = ((q+3+1 : Nat) : Cost)
    rw [one_mul,Nat.cast_add (q+3) 1,Nat.cast_one,add_comm]
  · refine fee.trans_eq ?_
    change ((u * 1 : Nat) : Cost) / Fintype.card N +
      ((1 * (q+3) : Nat) : Cost) * ((ell : Cost) / Fintype.card Word) = _
    rw [Nat.mul_one,Nat.one_mul]
    rfl

theorem viaGeneric (base : ReplayKit.prior (PublicDate.install s auth) pre u)
    (previous : Applied.EntryCost.guarantee (priorPort) (Route.project dropPM d) pre u 2) :
    conclusion s d pre u auth := by
  have limits := measures s d pre u base
  have cost : probability tr lost ≤ charge q u (Fintype.card N) := limits.2.2.2.2
  have bound : (game2).miss (oldRead) shuffle ≤ earlierBound s d pre u auth := previous.2.2.2.1
  have transfer := logged s d pre (draw N) (oracleA) shuffle
    (priorPort).issuer (priorPort).localTest
  have miss := transfer.trans (add_le_add (add_le_add bound cost) le_rfl)
  refine ⟨limits,transfer,miss,le_trans ?_ miss⟩
  change _ ≤ probability tr (failure s d pre (draw N) (oracleA) (fun _ log m => m ∈ log))
  apply prob_mono
  rintro z _ ⟨acc,fail⟩
  refine ⟨acc,?_⟩
  rintro ⟨r,out,m,_,ok⟩
  exact fail ⟨r,out,m,trivial,ok⟩

theorem sharp (p : conclusion s d pre u auth) :
    (game3).miss (read3) shuffle ≤ (game2).miss (oldRead) shuffle +
      charge q u (Fintype.card N) + probability tr link ∧
    mean tr (game3).executions ≤ ((q+4 : Nat) : Cost) :=
  ⟨p.2.1.trans (add_le_add (add_le_add le_rfl p.1.2.2.2.2) le_rfl),p.1.2.2.2.1⟩

open SignedPrefix IssuePrefix
variable {J C : Type} (src : Source J K Vector6 C) (ok : K → Vector6 → Bool) (cap : Nat)
  (b : Plan (Query K N D G F) K Vector6 C S)
local notation "rule" => (publicRule false (policy ok))
local notation "start" => (IssuePrefix.first (guarded src (rule)) u cap b)

theorem issued (valid : honest (PublicDate.install s auth) src)
    (previous : Applied.SignedEntries.publicBound (PublicDate.install s auth)
      src (rule) u cap b (Route.project dropPM d)) :
    issuedConclusion s d u auth src ok cap b :=
  ⟨previous.1,viaGeneric s d (start) u auth
    (Applied.SignedEntries.paid _ src (rule) u cap b valid).2 previous.2⟩

end
end CredProofs.ReplayApplications

namespace CredProofs.ReplayApplications
open Schemes Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Applied Applied.OverlapReuse IssuePrefix Applied.RouteB
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]

theorem ps (cfg : PsPort.Config G H V N D) (base : cfg.signBase ≠ 0)
    (ok : PsPort.Key H → Vector6 → Bool) (u cap : Nat)
    (b : Plan (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (Triad.Submitted (PsPort.Key H) N D G (PsPort.Body G)) q) :
    issuedConclusion (PsPort.inputs cfg) d u (PsRead.credential cfg)
      (SignedPrefix.psIssuer cfg) ok cap b :=
  issued _ d u _ _ ok cap b (SignedPrefix.psValid cfg base)
    (SignedDate.ps cfg base (policy ok) u cap b (Route.project dropPM d))

theorem bbs [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (ok : H → Vector6 → Bool) (u cap : Nat)
    (b : Plan (Triad.Query H N D G (BbsPort.First G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (Triad.Submitted H N D G (BbsPort.Body G)) q) :
    issuedConclusion (BbsPort.inputs cfg) d u (BbsRead.credential cfg)
      (SignedPrefix.bbsIssuer cfg) ok cap b :=
  issued _ d u _ _ ok cap b (SignedPrefix.bbsValid cfg)
    (SignedDate.bbs cfg (policy ok) u cap b (Route.project dropPM d))

end
end CredProofs.ReplayApplications
