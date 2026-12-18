-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet
import DeviceBinding.BbsDateSampleLayout
import DeviceBinding.PSDateClient

/-! A one-message test with the actual DATE range proof. The group basis,
cyclicity and nonzero G2 point are external inputs, just as in the wallets.
Small, related generators make this an algebraic regression only. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Fixture
open BbsVectorPrivacy
structure Basis where
  g : BlsG1
  h : BlsG2
  nz : g ≠ 0
  nz₂ : h.val ≠ 0
  cyclic : Function.Bijective (fun r : BLSScalar => r • g)

def request : Request :=
  ⟨⟨1,⟨[68,79,66],by decide⟩,⟨[],by decide⟩⟩,0,0,3,by decide,by decide⟩

def nonce : PluginNonce := ⟨[42],by decide⟩

variable (b : Basis)
def gens : PedGens BlsG1 := ⟨(2 : BLSScalar) • b.g,b.g⟩

def common : BlsG1 := (1 : BLSScalar) • (gens b).Y0 + (1 : BLSScalar) • (gens b).Y1

theorem three : common b = (3 : BLSScalar) • b.g := by
  unfold common gens
  simp only [one_smul]
  module

theorem point : common b ≠ 0 := by
  rw [three]
  exact smul_ne_zero (by decide : (3 : BLSScalar) ≠ 0) b.nz

def sharp : Parameters :=
  ⟨(4 : BLSScalar) • b.g,(4 : BLSScalar) • b.g,b.g,
    (2 : BLSScalar) • b.g,(3 : BLSScalar) • b.g,gens b,[35]⟩

def tag : Credential := ⟨(3 : BLSScalar) • b.g,1,1,1⟩

def draws : Coins := ⟨1,1,1,fun _ => 1,1⟩

theorem ready : Eligible (sharp b) request (tag b) draws 1 1 := by
  refine ⟨⟨?_,?_,b.nz,?_,?_,?_⟩,one_ne_zero,one_ne_zero,?_,point b,?_,?_⟩
  · exact (one_smul _ _).symm
  · exact smul_ne_zero (by decide : (4 : BLSScalar) ≠ 0) b.nz
  · exact smul_ne_zero (by decide : (3 : BLSScalar) ≠ 0) b.nz
  · exact (by decide : (1 : BLSScalar) + 1 ≠ 0)
  · unfold numerator tag sharp
    dsimp
    module
  · exact (by decide : (1 : BLSScalar) + 1 ≠ 0)
  · exact Nat.zero_le _
  · exact (by decide : (1 : BLSScalar).val ≤ 3)

def setup : BbsIssuerSetup 1 :=
  ⟨b.h,⟨b.g,(2 : BLSScalar) • b.g,fun _ => (3 : BLSScalar) • b.g⟩,
    [68],fun _ _ => some 1⟩

def bbs : BbsDate.Config 1 1 BLSScalar :=
  ⟨setup b,⟨b.h,b.nz₂,1,rfl⟩,by decide,gens b,[66],id,by simp [List.ofFn_succ],
    request,id,fun _ => True⟩

def stmt : Statement BLSScalar BlsG1 BlsG2 1 1 :=
  ⟨b.g + (1 : BLSScalar) • ((2 : BLSScalar) • b.g),fun _ => (3 : BLSScalar) • b.g,
    gens b,fun _ => common b,id,b.h,b.h⟩

def witness : Witness BLSScalar BlsG1 1 1 := ⟨(3 : BLSScalar) • b.g,1,fun _ => 1,fun _ => 1⟩

def single (digest : BindingDigest) : (bbs b).Single 1 :=
  ⟨⟨⟨#[42]⟩,by decide⟩,digest,[],fun _ => none,stmt b,b.cyclic⟩

variable (digest : BindingDigest)

def registered : (single b digest).Registered := by
  refine ⟨fun a => ?_,rfl,rfl,?_,List.nodup_nil,List.disjoint_nil_left _⟩
  · refine ⟨id,rfl,fun i => by fin_cases i; rfl,fun _ => rfl,fun _ => rfl,?_,rfl,rfl,?_,
      by decide,by decide,by decide⟩
    · change b.g + (1 : BLSScalar) • ((2 : BLSScalar) • b.g) +
        [((0 : BLSScalar) • ((3 : BLSScalar) • b.g))].sum = _
      simp [single,stmt]
    · change (List.ofFn fun i : Fin 1 => i.val).Pairwise (· < ·)
      simp [List.ofFn_succ]
  · intro a
    rfl

theorem admitted : (single b digest).Admitted (witness b) 1 := by
  have E : signedPoint (stmt b) (witness b) =
      (1 + 1 : BLSScalar) • ((3 : BLSScalar) • b.g) := by
    change b.g + (1 : BLSScalar) • ((2 : BLSScalar) • b.g) +
      (∑ _i : Fin 1, (1 : BLSScalar) • ((3 : BLSScalar) • b.g)) = _
    rw [Fin.sum_univ_one]
    module
  have A := smul_ne_zero (by decide : (3 : BLSScalar) ≠ 0) b.nz
  refine ⟨⟨⟨A,one_ne_zero,one_ne_zero,?_,E.symm,one_smul _ _⟩,fun _ => rfl⟩,
    rfl,Nat.zero_le _,?_⟩
  · exact E.symm ▸ smul_ne_zero (by decide : (1 + 1 : BLSScalar) ≠ 0) A
  · exact (by decide : (1 : BLSScalar).val ≤ 3)

def ps : PSDate.Config 1 1 0 BLSScalar :=
  ⟨gens b,b.h,[80],id,by simp [List.ofFn_succ],Fin.elim0,by simp,by simp,request,id,fun _ => True⟩

def psHolder : PSDate.Holder 1 BLSScalar :=
  (ps b).issuedHolder ⟨b.g,b.nz⟩ (fun _ => 1) (1,fun _ => 1) 1

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

theorem psReady : (ps b).Valid (psHolder b) e := by
  refine ⟨?_,Nat.zero_le _,?_⟩
  · exact Credential.PS.sign_correct e b.h (1,fun _ => 1) (fun _ : Fin 1 => 1)
      ((↑(1 : BLSScalarˣ) : BLSScalar) • b.g) (smul_ne_zero (Units.ne_zero _) b.nz)
  · exact (by decide : (1 : BLSScalar).val ≤ 3)
end Fixture
end DeviceBinding.SharpDate
