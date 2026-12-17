import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftedPresentationInduces
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem preserves_cubeChartOfGenerator_of_isConstantCoeffSection (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K')
    (hmove : IsConstantCoeffSection τ') (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (hv : ∀ a, τ' (v a) = C (v a))
    {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) {g : K}
    (hkeep : Preserves τ (A₁ : Set K)) (hsc : IsUnitMultiple (A₁ : Set K) τ g) :
    Preserves τ' (cubeChartOfGenerator i A₁ g v N) := by
  rw [cubeChartOfGenerator_eq]
  have hBn : cubeAlgebra i A₁ g v N ≤ GlobalPresentations.normalization (cubeAlgebra i A₁ g v N) := le_normalization _
  apply hKp.mapsCoeffsInto_normalization τ' hmove (cubeAlgebra_fg i A₁ g v N hA₁.1) (isFractionSubalgebra_cubeAlgebra i A₁ g v N hQ hA₁.2.1)
  intro f hf
  refine hKp.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ' (B := GlobalPresentations.normalization (cubeAlgebra i A₁ g v N)) ?_ f hf
  rintro x ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · change HasCoeffsIn _ (τ' (i a))
    rw [hi]; intro d; rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hkeep a ha d, rfl⟩)))
  · rw [hv]; exact hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  · obtain ⟨u, hu, -, hτg⟩ := hsc
    have hva : v a ≠ 0 := hQ.2.1.ne_zero a
    have hC0 : (C (v a) : MvPowerSeries (Fin n) K') ≠ 0 := by
      intro h; apply hva; have := congrArg constantCoeff h; simpa using this
    have e1 : τ' (i g ^ N a / v a) * C (v a) = C (i g ^ N a) * (mapCoeffs i u) ^ N a := by
      rw [← hv a, ← map_mul, div_mul_cancel₀ _ hva, map_pow, hi, hτg, mapCoeffs_eq_map,
        mapCoeffs_eq_map, map_mul, map_C, mul_pow, map_pow]
      rfl
    have key : τ' (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapCoeffs i u) ^ N a := by
      apply mul_right_cancel₀ hC0
      rw [e1, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hva]
    rw [key]
    refine hasCoeffsIn_mul (hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))) (hasCoeffsIn_pow (fun d => ?_) _)
    rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hu d, rfl⟩)))

theorem preserves_liftPres_cubeChartOfGenerator (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (p : LocalPresentation k K) {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) {g : K}
    (hkeep : Preserves p.τ (A₁ : Set K)) (hsc : IsUnitMultiple (A₁ : Set K) p.τ g) :
    Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N) :=
  preserves_cubeChartOfGenerator_of_isConstantCoeffSection hKp i v N hQ p.N p.τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (isConstantCoeffSection_liftPres hPowerSeriesHomExtensionLaws i v N hQ p) (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ p)
    (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p) hA₁ hkeep hsc

theorem isAdaptedToChart_liftPres_cubeChartOfGenerator (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hAB : CarrierBaseChange k) (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) {A₀ A₁ : Subalgebra k K} (hp : p.IsAdaptedToChart A₀) (hA₀ : GlobalPresentations.IsAffineChart A₀)
    (h01 : A₀ ≤ A₁) {g : K} (hC : GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₁ g v N))
    (hkeep' : Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N)) :
    (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).IsAdaptedToChart (cubeChartOfGenerator i A₁ g v N) :=
  hAB A₀ (cubeChartOfGenerator i A₁ g v N) (i.comp A₀.val) p (liftPres hPowerSeriesHomExtensionLaws i v N hQ p) v hp hC
    (fun a => map_mem_cubeChartOfGenerator i A₁ g v N (h01 a.2))
    (inducesPresentation_liftPres hPowerSeriesHomExtensionLaws i v N hQ p (hKp.kalg hp).1 (hKp.kalg hp).2) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p)
    (by have := adjoin_range_union_eq_top i A₀ v N hQ hA₀.2.1; exact this) hkeep'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
