import Desingularization.SemistableReduction.SeriesFamilies.PrincipalChartUnitMultiple
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem preservesCoeffs_cubeChart_of_extension (hKp : CoeffPreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (n : ℕ) (τ : K →ₐ[k] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[k] MvPowerSeries (Fin n) K')
    (hmove : IsDeformation τ') (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (hv : ∀ a, τ' (v a) = C (v a))
    {A₁ : Subalgebra k K} (hA₁ : Desingularization.LogRegularModels.IsAffineChart A₁) {g : K}
    (hkeep : PreservesCoeffs τ (A₁ : Set K)) (hsc : MapsToUnitMultiple (A₁ : Set K) τ g) :
    PreservesCoeffs τ' (cubeChartOfGenerator i A₁ g v N) := by
  rw [cubeChartOfGenerator_eq_normalize]
  have hBn : adjoinVarsAndPowDivVars i A₁ g v N ≤ Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A₁ g v N) := le_normalize _
  apply hKp.mapsCoeffsInto_normalization τ' hmove (adjoinVarsAndPowDivVars_fg i A₁ g v N hA₁.1) (spansFractionField_adjoinVarsAndPowDivVars i A₁ g v N hQ hA₁.2.1)
  intro f hf
  refine hKp.kadjoin τ' (B := Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A₁ g v N)) ?_ f hf
  rintro x ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · change HasCoeffsIn _ (τ' (i a))
    rw [hi]
    intro d
    rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hkeep a ha d, rfl⟩)))
  · rw [hv]
    exact hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  · obtain ⟨u, hu, -, hτg⟩ := hsc
    have hva : v a ≠ 0 := hQ.2.1.ne_zero a
    have hC0 : (C (v a) : MvPowerSeries (Fin n) K') ≠ 0 := by
      intro h
      apply hva
      have := congrArg constantCoeff h
      simpa using this
    have e1 : τ' (i g ^ N a / v a) * C (v a) = C (i g ^ N a) * (mapCoeffs i u) ^ N a := by
      rw [← hv a, ← map_mul, div_mul_cancel₀ _ hva, map_pow, hi, hτg, mapCoeffs_eq_map,
        mapCoeffs_eq_map, map_mul, map_C, mul_pow, map_pow]
      rfl
    have key : τ' (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapCoeffs i u) ^ N a := by
      apply mul_right_cancel₀ hC0
      rw [e1, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hva]
    rw [key]
    refine hasCoeffsIn_mul (hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))))
      (hasCoeffsIn_pow (fun d => ?_) _)
    rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hu d, rfl⟩)))

theorem preservesCoeffs_liftPresentation_cubeChart (hDeformationExtension : DeformationExtensionProperties k) (hKp : CoeffPreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (p : LocalPresentation k K) {A₁ : Subalgebra k K} (hA₁ : Desingularization.LogRegularModels.IsAffineChart A₁) {g : K}
    (hkeep : PreservesCoeffs p.τ (A₁ : Set K)) (hsc : MapsToUnitMultiple (A₁ : Set K) p.τ g) :
    PreservesCoeffs (liftPresentation hDeformationExtension i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N) :=
  preservesCoeffs_cubeChart_of_extension hKp i v N hQ p.N p.τ (liftPresentation hDeformationExtension i v N hQ p).τ (isDeformation_liftPresentation_expand hDeformationExtension i v N hQ p) (liftPresentation_expand_map hDeformationExtension i v N hQ p)
    (liftPresentation_expand_vars hDeformationExtension i v N hQ p) hA₁ hkeep hsc

theorem isAlgebraicOn_liftPresentation_cubeChart (hDeformationExtension : DeformationExtensionProperties k) (hAB : CarrierBaseChange k) (hKp : CoeffPreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) {A₀ A₁ : Subalgebra k K} (hp : p.IsAlgebraicOn A₀) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (h01 : A₀ ≤ A₁) {g : K} (hC : Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i A₁ g v N))
    (hkeep' : PreservesCoeffs (liftPresentation hDeformationExtension i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N)) :
    (liftPresentation hDeformationExtension i v N hQ p).IsAlgebraicOn (cubeChartOfGenerator i A₁ g v N) :=
  hAB A₀ (cubeChartOfGenerator i A₁ g v N) (i.comp A₀.val) p (liftPresentation hDeformationExtension i v N hQ p) v hp hC
    (fun a => map_mem_cubeChartOfGenerator i A₁ g v N (h01 a.2))
    (induces_liftPresentation hDeformationExtension i v N hQ p (hKp.kalg hp).1 (hKp.kalg hp).2) (liftPresentation_expand_vars hDeformationExtension i v N hQ p)
    (by have := adjoin_image_union_range_eq_top i A₀ v N hQ hA₀.2.1; exact this) hkeep'

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
