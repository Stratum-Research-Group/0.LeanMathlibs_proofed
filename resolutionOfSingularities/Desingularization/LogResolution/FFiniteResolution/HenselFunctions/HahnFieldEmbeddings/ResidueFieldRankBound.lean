import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ResidueAction
import Desingularization.LogResolution.ThickLocalUniformization.FlatSupportBound
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

instance instIsScalarTowerIntermediateField (k₁ : IntermediateField k κ) (L : IntermediateField k₁ κ) (M : IntermediateField L κ) :
    IsScalarTower k M κ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (ι₀ v) in
def NiceBasePoints : Prop :=
  ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, HasResidueMap ι₀ Q → ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∃ D : Set κ, D.Finite ∧
    ∀ f γ, (ρ (Q f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure D

theorem isRkFinite_residueIntermediateField_of_pointsOver (hN : NiceBasePoints ι₀ v) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg : HasResidueMap ι₀ P) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P) := by
  obtain ⟨ρ, hρ, S, hS, h⟩ := hN P hP hg
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_eq_of_sameGraded (Desingularization.AbsorbingWords.sameGraded_comp_of_mem_grTrivialAut P hρ)]
  refine ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).isRkFinite_of_finite hS).closure.subset ?_
  rintro _ ⟨f, -, rfl⟩
  exact h f 0

theorem isRkFinite_residueIntermediateField (hN : NiceBasePoints ι₀ v) (x : GradedClassOver K v ι₀) : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (residueIntermediateField x) := by
  obtain ⟨Q, hQ, e, hg⟩ := x.2
  rw [coe_residueIntermediateField, e]
  exact isRkFinite_residueIntermediateField_of_pointsOver hN hQ hg

theorem exists_conj_pointClass_coeff_mem_closureField (hN : NiceBasePoints ι₀ v) (y₀ : PointClassOver K v ι₀) (L : IntermediateField ι₀.fieldRange κ) :
    ∃ (ρ : isometriesFixingResidue k κ ι₀.fieldRange) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hPg : HasResidueMap ι₀ P) (D : Set κ),
      ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ D.Finite ∧ ρ • y₀ = pointClass v P hP hPg ∧
      ∀ f γ, (P f).coeff γ ∈ range (algebraMap (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ) := by
  obtain ⟨Q, hQ, hg, rfl⟩ := exists_eq_pointClass y₀
  obtain ⟨ρ, hρ, D, hD, h⟩ := hN Q hQ hg
  let ρ' : isometriesFixingResidue k κ ι₀.fieldRange := ⟨⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩, mem_isometriesFixingResidue_of_mem_grTrivialAut (σ := ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩) hρ⟩
  refine ⟨ρ', (ρ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩ (Q f)).trans (hQ f),
    hg.comp ρ', D, hρ, hD, rfl, fun f γ => ?_⟩
  rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.range_algebraMap_closureField, Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_eq_closure_union_range_algebraMap (K := ι₀.fieldRange)]
  exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure_subset_closure subset_union_right (h f γ)

theorem exists_isFlat_eRk_le_of_countableNearbyFiber [IsAlgClosed κ] (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ)
    {n : ℕ} {t : Fin n → K} (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q)
    (y₀ y : PointClassOver K v ι₀) (S : Set κ) (fS : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite S)
    (hS : ∀ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y₀ = y₀ → (∀ c ∈ S, residueAction ι₀ σ c = c) → σ • y = y) :
    ∃ S' : Set κ, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).IsFlat S' ∧ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).eRk S' ≤ n ∧
      ∀ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y₀ = y₀ → (∀ c ∈ S', residueAction ι₀ σ c = c) → σ • y = y := by
  obtain ⟨ρ, P, hP, hPg, D, hρ, hD, e, hc⟩ := exists_conj_pointClass_coeff_mem_closureField hN y₀ (residueIntermediateField (gradedClass y₀))
  have hLf := isRkFinite_residueIntermediateField hN (gradedClass y₀)
  refine exists_isFlat_eRk_le_of_fixing_of_lift (residueAction ι₀) _ y₀ (fun h => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hLf).1 h))
    (fun σ hσ => residueAut_apply_eq_of_mem_residueFieldOfClass (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) _ (by
      show (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • residueClass y₀.1 = residueClass y₀.1
      rw [← residueClass_smul, ← PointClassOver.coe_smul, hσ]))
    (fun τ => ?_) (Matroid.isRkFinite_of_finite _ hD) (fun y hy => ?_) y S ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hLf).2 fS) hS
  · obtain ⟨σ, h1, h2⟩ := exists_smul_eq_self_residueAction_eq y₀ (τ.restrictScalars ι₀.fieldRange) fun c hc => τ.commutes ⟨c, hc⟩
    exact ⟨σ, h1, fun c => by rw [h2]; rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.flatSupportBoundOfFibers k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ n t P hc (ρ • y).1.1
    (fun Q hQ => by
      obtain ⟨Q₀, hQ₀, e₀⟩ := (ρ • y).1.2
      rw [e₀] at hQ
      exact hfib Q fun f => ((Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 hQ).norm_eq f).symm.trans (hQ₀ f))
    (fun g hg hf => by
      let g' : isometriesFixingResidue k κ ι₀.fieldRange := ⟨g, mem_isometriesFixingResidue_of_mem_grTrivialAut hg⟩
      have h0 : (ρ⁻¹ * g' * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
        rw [e]
        exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext hf))))
      have h1 := hy (ρ⁻¹ * g' * ρ) h0 fun c => by
        rw [residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hg]
        rfl
      exact congrArg (fun z : PointClassOver K v ι₀ => z.1.1) (conj_smul_eq_iff.1 h1))
  refine ⟨A, h1, h2, fun σ hσ hA => ?_⟩
  let τ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ := AlgEquiv.ofRingEquiv
    (f := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).toRingEquiv) fun x => hA _ (h1.closure ▸ Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure A x)
  let act : isometriesFixingResidue k κ ι₀.fieldRange := ⟨Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k τ, fun c hc => by rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom]; exact σ.2 c hc⟩
  have h4 : (ρ⁻¹ * act * ρ) • y = y := conj_smul_eq_iff.2 (Subtype.ext (Subtype.ext (h3 τ hA)))
  have h5 : (ρ⁻¹ * act * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
    rw [e]
    exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc τ))))
  have h6 : residueAction ι₀ (ρ⁻¹ * act * ρ) = residueAction ι₀ σ := AlgEquiv.ext fun c => by
    rw [residueAction_apply, residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom τ c
  have h7 := hy ((ρ⁻¹ * act * ρ)⁻¹ * σ) (by rw [mul_smul, hσ, inv_smul_eq_iff, h5])
    fun c => by rw [map_mul, map_inv, h6, inv_mul_cancel]; rfl
  rwa [mul_smul, inv_smul_eq_iff, h4] at h7

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
