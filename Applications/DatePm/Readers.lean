import Proofs.Qualification.Native
import DeviceBinding.DatePmMembers

/-! No dependency on an installed credential format or issuer. -/
namespace Applications.DatePm
open DeviceBinding Socket Star DeviceBinding.AcceptedTranscript
open DeviceBinding.DatePm Spec.Native
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
variable {N k : ℕ} (d : DateRangePortConfig N) (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1)

def ports : Ports 2 where
  Statement := Statements k
  Proof := LocalProof k
  Result i := (interpretations d pm pg i).Result
  compatible i := (method d pm pg i).TranscriptPair
  read := readOne d pm pg
  valid i := (interpretations d pm pg i).Holds pg

abbrev Original (N k : Nat) := Input N × PairProof k
def joint : Joint (ports d pm pg) (Original N k) (PairProof k) where
  view q := view d pm q.1
  evidence q b := evidence d pm pg q.1 q.2 b
  read q b := recover d pm pg q.1 q.2 b

def entries (a : PairProof k) : ∀ i, LocalProof k i :=
  Fin.cases a.1 (fun _ => a.2)

def split : Split (ports d pm pg) (Original N k) (PairProof k) where
  first q := entries q.2
  sibling := entries

def decorated : Decoration (ports d pm pg) where
  Proof i := LocalProof k i × FieldWord
  strip _ := Prod.fst
  compatible i := CompatPair (compactScalarWordFS (method d pm pg i))
    (slot1 bbsScalarView BbsDate.ell)

theorem qualification_iff :
    (ports d pm pg).Qualified ↔
      ∀ i (s : Statements k i) (a b : LocalProof k i),
        (method d pm pg i).TranscriptPair s a b →
        (interpretations d pm pg i).Holds pg s (readOne d pm pg i s a b) := Iff.rfl

theorem qualified : (ports d pm pg).Qualified :=
  (qualification_iff d pm pg).mpr (DeviceBinding.DatePm.qualified d pm pg)

theorem matchesOriginal : (split d pm pg).Matches (ports d pm pg) (joint d pm pg) := by
  constructor
  · intro q b h i
    fin_cases i
    · exact h.1
    · exact h.2
  · intro q b i
    fin_cases i <;> rfl

def certified := Proofs.Native.certify (joint d pm pg) (split d pm pg)
  (qualified d pm pg) (matchesOriginal d pm pg)

/-- The new construction returns the old certificate including all data.
The two proofs of soundness may differ. The frozen term is preserved separately. -/
def native : Socket.Credential.Blocks.Native pg (Statements k) (interpretations d pm pg)
    (Original N k) (PairProof k) where
  view := (certified d pm pg).data.view
  evidence := (certified d pm pg).data.evidence
  read := (certified d pm pg).data.read
  sound := (certified d pm pg).sound

theorem certificate_eq : native d pm pg = DeviceBinding.DatePm.certificate d pm pg := rfl

theorem joint_iff : (joint d pm pg).Qualified (ports d pm pg) ↔
    ∀ q a b, evidence d pm pg q a b → ∀ i,
      (interpretations d pm pg i).Holds pg (view d pm q i) (recover d pm pg q a b i) :=
  ⟨fun h q a => h (q,a),fun h q => h q.1 q.2⟩

theorem wordCompatible : (decorated d pm pg).Respects (ports d pm pg) :=
  fun i s a b h => compactScalarWordFS_transcriptPair (method d pm pg i) s a b h

theorem wordQualified : (decorated d pm pg).Qualified (ports d pm pg) :=
  Proofs.Native.decorated _ (qualified d pm pg) (wordCompatible d pm pg)

end
end Applications.DatePm
