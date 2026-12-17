import Desingularization.HahnEmbedding.ResidueAutomorphism
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.AbsorbingWords Desingularization.AbsorbingWords.GaussPointIsometries

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ]

def HasResidueMap (ι₀ : g →ₐ[k] κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  ∀ c : g, ‖Q (algebraMap g K c)‖ ≤ 1 ∧ (Q (algebraMap g K c)).coeff 0 = ι₀ c

variable (k κ) in
noncomputable def isometriesFixingResidue (k₁ : IntermediateField k κ) : Subgroup (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) where
  carrier := {σ | ∀ c ∈ k₁, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut σ c = c}
  one_mem' := fun c _ => by simp
  mul_mem' := fun {a b} ha hb c hc => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (a * b) c = c
    rw [map_mul, AlgEquiv.mul_apply, hb c hc, ha c hc]
  inv_mem' := fun {a} ha c hc => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut a⁻¹ c = c
    rw [map_inv]
    conv_lhs => rw [← ha c hc]
    exact (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut a).symm_apply_apply c

theorem HasResidueMap.comp {ι₀ : g →ₐ[k] κ} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) (σ : isometriesFixingResidue k κ ι₀.fieldRange) :
    HasResidueMap ι₀ ((((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) := fun c => by
  refine ⟨(Desingularization.AbsorbingWords.isometricAut.norm_apply _ _).trans_le (h c).1, ?_⟩
  change (((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Q (algebraMap g K c))).coeff 0 = ι₀ c
  rw [← Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero _ (h c).1, (h c).2]
  exact σ.2 _ ⟨c, rfl⟩

variable (v : AbsoluteValue K ℝ)

variable (K) in
def PointClassOver (ι₀ : g →ₐ[k] κ) : Type _ := {y : Desingularization.AbsorbingWords.PointClassOver k κ v // ∃ Q hQ, y = Desingularization.AbsorbingWords.mkPointClassOver Q hQ ∧ HasResidueMap ι₀ Q}

variable (K) in
def GradedClassOver (ι₀ : g →ₐ[k] κ) : Type _ :=
  {x : Desingularization.AbsorbingWords.GradedEmbedding k κ v // ∃ Q hQ, x = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩ ∧ HasResidueMap ι₀ Q}

noncomputable instance instMulActionIsometriesFixingResiduePointClassOver
    (ι₀ : g →ₐ[k] κ) : MulAction (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) where
  smul σ y := ⟨(σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • y.1, by
    obtain ⟨Q, hQ, e, h⟩ := y.2
    exact ⟨_, fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply _ (Q f)).trans (hQ f), by rw [e]; rfl, h.comp σ⟩⟩
  one_smul y := Subtype.ext (one_smul (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) y.1)
  mul_smul a b y := Subtype.ext (mul_smul (a : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) b y.1)

noncomputable instance instMulActionIsometriesFixingResidueGradedClassOver
    (ι₀ : g →ₐ[k] κ) : MulAction (isometriesFixingResidue k κ ι₀.fieldRange) (GradedClassOver K v ι₀) where
  smul σ x := ⟨(σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • x.1, by
    obtain ⟨Q, hQ, e, h⟩ := x.2
    exact ⟨_, fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply _ (Q f)).trans (hQ f), by rw [e]; rfl, h.comp σ⟩⟩
  one_smul x := Subtype.ext (one_smul (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) x.1)
  mul_smul a b x := Subtype.ext (mul_smul (a : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) b x.1)

theorem PointClassOver.coe_smul {ι₀ : g →ₐ[k] κ} (σ : isometriesFixingResidue k κ ι₀.fieldRange) (y : PointClassOver K v ι₀) :
    (σ • y).1 = (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • y.1 := rfl

theorem GradedClassOver.coe_smul {ι₀ : g →ₐ[k] κ} (σ : isometriesFixingResidue k κ ι₀.fieldRange) (x : GradedClassOver K v ι₀) :
    (σ • x).1 = (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • x.1 := rfl

noncomputable def pointClass {ι₀ : g →ₐ[k] κ} (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q) :
    PointClassOver K v ι₀ := ⟨Desingularization.AbsorbingWords.mkPointClassOver Q hQ, Q, hQ, rfl, h⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
