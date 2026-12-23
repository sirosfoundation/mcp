import CredProofs.Security.Honest.Trial
import CredProofs.Security.Honest.Points
import CredProofs.Security.Issuer.Refusal

/-! App. C. Account separately for signing, openings, holder and the optional mask. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.KeyedRate
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events

theorem issued {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (d : Law F) (B : G) (Y : Fin 6 → G) (x : F)
    (P : G) (m : Fin 6 → F) (sig : G × F)
    (h : possible (Keyed.issue d B Y x P m) (some sig)) :
    x + sig.2 ≠ 0 ∧ (x + sig.2) • sig.1 = Keyed.numerator B Y P m := by
  simp only [possible,Keyed.issue,mem_support_bind_iff] at h
  obtain ⟨a,_,h⟩ := h
  split at h
  · simp at h
  · rename_i ok
    simp at ok
    simp only [mem_support_pure_iff,Option.some.injEq] at h
    subst sig
    exact ⟨ok.2,smul_inv_smul₀ ok.2 _⟩

theorem price {A : Type} (p : Law A) (f : A → Law Status)
    (P : A → Prop) (C : Prop) (k : Cost)
    (h : ∀ a, possible p a →
      probability (f a) Predicates.pass = fee (P a ∧ C) * k) :
    probability (p >>= f) Predicates.pass = fee C * (probability p P * k) := by
  rw [← mul_assoc,mul_comm (fee C),mul_assoc]
  apply contingent
  intro a ha
  rw [h a ha,← mul_assoc]
  by_cases aok : P a
  · rw [and_iff_right aok,fee_true aok,one_mul]
  · rw [fee_false (show ¬(P a ∧ C) from fun e => aok e.1),fee_false aok,zero_mul,zero_mul,zero_mul]

theorem sharp_rate :
  ∀ {F G N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (I H B : G) (Y : Fin 6 → G) (x v : Fˣ),
    1 < Fintype.card F → u.eligible m → uniform d.field → uniform d.units →
    Relations.sharpBases I H → I ≠ 0 → H ≠ 0 →
    Keyed.numerator B Y (v.val • H) (encode F m) ≠ 0 →
    let run := Honest.keyed u d m I H B Y x v
    probability run (success m) = keyedRate (Fintype.card F) (width pm) pm ∧
    ∃ z, possible run z ∧ success m z := by
  intro F G N D _ _ _ _ _ _ pm u d m I H B Y x v big ok uf _ distinct inz hn nz
  let V := encode F m
  let s := 1 - (Fintype.card F : Cost)⁻¹
  let vals := fun k => V (offset pm k).succ
  let cond := fun ρ : Fin (width pm) → F => ∀ k, vals k • u.g + ρ k • u.h ≠ 0
  have result : probability (keyed u d m I H B Y x v) (success m) =
      keyedRate (Fintype.card F) (width pm) pm := by
    unfold keyed
    refine (Trial.single _ _ _ _ (s^width pm * (s * s^pm.toNat)) ?_).trans ?_
    · intro sig hs n
      obtain ⟨en,eq⟩ := issued _ _ _ _ _ _ sig hs
      refine (contingent _ _ _ cond (s * s^pm.toNat) ?_).trans ?_
      · intro ρ _
        apply toss
        intro i _
        apply toss
        intro j _
        obtain ⟨nzsig,na,_,nd,point⟩ := Points.correct x _ sig i j nz eq
        refine (price _ _ (fun t => (v.val+t) • H ≠ 0) (cond ρ) (s^pm.toNat) ?_).trans ?_
        · intro t _
          apply toss
          intro hm _
          apply toss
          intro a _
          apply toss
          intro b _
          apply toss
          intro c _
          apply toss
          intro s₀ _
          apply toss
          intro ma _
          apply toss
          intro mb _
          apply toss
          intro p _
          apply toss
          intro q _
          rw [show s^pm.toNat = _ from (Predicates.predicates u d m ok uf n ρ).symm]
          apply Trial.transform
          intro y
          refine ⟨fun h => ⟨h.1.2.2.1,h.1.2.2.2,h.2.2.2.2.1⟩,?_⟩
          rintro ⟨⟨ht,hc⟩,hy,hv⟩
          exact ⟨⟨na,nd,⟨ht,hc⟩,hy⟩,nzsig,en,eq,hv,
            Points.first H (v.val+t) hm (decode p),
            Points.second B H u.g u.h Y v.val V _ sig i j t ρ (a,b,c,s₀,ma,mb) (decode q),
            distinct,⟨inz,smul_ne_zero x.ne_zero inz,rfl,point⟩,na,nd,ht,hc,rfl,rfl⟩
        · rw [Prepared.holder d.field v.val H uf hn]
      · exact congrArg (· * (s*s^pm.toNat))
          (Prepared.commitments d.field u.g u.h vals uf ok.2.2.1 ok.2.2.2.1)
    · rw [Trial.not_refused,Issuer.Refusal.keyed _ _ _ _ _ _ uf x.ne_zero
        (smul_ne_zero v.ne_zero hn) nz]
      change s * _ = s^_
      cases pm <;> simp [width] <;> ring
  exact ⟨result,live _ _ (result.trans_ne (Guards.positive big _))⟩

end CredProofs.Security.Honest.KeyedRate
