import CredProofs.Theory.Reuse.Opening
import CredProofs.Theory.Composition.Attachment

/-! §VI.D. The added member can refuse. The entire law includes the refusal and the old response. -/
namespace CredProofs.Theory.Reuse.Visible
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples Lemmas.Probability.Distance Opening
open CredProofs.Theory.Composition

variable (b : Bool)
abbrev d := (second b).edit bit false stmt w bitSim () (secondSim b)
abbrev extra := (second b).added bit false stmt w bitSim () (secondSim b)

theorem projection : Prod.fst <$> (fair >>= appendBit b) =ᵈ fair := by
  simp only [appendBit,map_bind,map_pure]
  apply EvalDistEq.trans _ (show (fair >>= pure) =ᵈ fair by rw [bind_pure])
  exact EvalDistEq.bind_right fair fun ρ => EvalDistEq.bind_const fair (pure ρ)

theorem stop : probability (fair >>= appendBit b) (fun x => x.2.2 = none) = (2 : Cost)⁻¹ := by
  have H (a : Bool) : probability (appendBit b a) (fun x => x.2.2 = none) = (2 : Cost)⁻¹ := by
    unfold appendBit
    rw [Coins.average]
    simp [probability]
  rw [Coins.average, H, H, ENNReal.add_div, ENNReal.add_halves]

theorem member_exact : (extra b).accurate 0 := by
  intro u x v _ _
  have law : (second b).system.real u x v =ᵈ (second b).system.simulated (secondSim b) u x := by
    refine EvalDistEq.bind_right fair fun h => ?_
    cases h <;> exact EvalDistEq.rfl
  exact (distance_congr law EvalDistEq.rfl).trans_le (distance_self _).le

theorem displayed_failure :
    probability ((second b).display bit stmt w ()) (fun z => z.2.2 = none) = (2 : Cost)⁻¹ := by
  let view : Bool → bit.View := fun r : Bool => (((),(),fun _ : Fin 1 => ()),(fun _ => ()),some (),
    Fin.cases (motive := fun _ : Fin 1 => Option Bool) (some r) (fun i => Fin.elim0 i))
  let showAt := fun h r : Bool => (view r,h,if h then some b else none)
  change probability (fair >>= fun h => fair >>= fun r => pure (showAt h r))
    (fun z => z.2.2 = none) = _
  rw [Coins.average,Coins.average,Coins.average]
  norm_num [showAt,probability]
  rw [ENNReal.div_self (by norm_num) (by norm_num),one_div]

theorem visible_failure : Paper.Ex.visibleFailure := by
  intro b
  have inst := Attachment.attachment_preserves_retained_laws bit false stmt w bitSim
    (second b) () (secondSim b) valid
    ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial,trivial⟩
  obtain ⟨cover,wire,real,sim⟩ := inst
  refine ⟨⟨projection b,stop b,EvalDistEq.rfl⟩,separation,cover.1,wire,member_exact b,sim,?_,
    displayed_failure b⟩
  have est := Attachment.hybrid (d b) cover.1
    (Attachment.additional_privacy (d b) (extra b) wire (member_exact b))
  have keep : (d b).drop <$> (d b).real =ᵈ (d b).simulated := by
    change id <$> bit.real stmt w =ᵈ bit.simulated bitSim stmt
    rw [id_map]
    exact full_law stmt w
  exact (distance_congr real.symm (sim.trans (keep.bind_left (d b).rebuild).symm)).trans
    (le_antisymm est zero_le)

end CredProofs.Theory.Reuse.Visible
