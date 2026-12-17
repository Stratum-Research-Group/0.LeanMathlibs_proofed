import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedLiftedPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem mapsCoeffsInto_cubeChart_of_extends (hKp : CoeffPreservationProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (n : ℕ) (τ : K →ₐ[k] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[k] MvPowerSeries (Fin n) K')
    (hmove : IsDeformationMap τ') (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (hv : ∀ a, τ' (v a) = C (v a))
    {A₁ : Subalgebra vk.integer K} (hA₁ : GlobalPrincipalization.IsAffineChart A₁) {g : K}
    (hkeep : MapsCoeffsInto τ (A₁ : Set K)) (hsc : ScalesByUnit (A₁ : Set K) τ g) :
    MapsCoeffsInto τ' (cubeChartOfGenerator i A₁ g v N) := by
  rw [cubeChartOfGenerator_eq_normalization]
  have hBn : adjoinCubeCoordinates i A₁ g v N ≤ GlobalPrincipalization.normalization (adjoinCubeCoordinates i A₁ g v N) := le_normalization _
  apply hKp.mapsCoeffsInto_normalization τ' hmove (adjoinCubeCoordinates_fg i A₁ g v N hA₁.1) (isFractionSubalgebra_adjoinCubeCoordinates i A₁ g v N hQ hA₁.2.1)
  intro f hf
  refine hKp.kadjoin τ' (B := GlobalPrincipalization.normalization (adjoinCubeCoordinates i A₁ g v N)) ?_ f hf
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

theorem mapsCoeffsInto_liftPresentation_cubeChart [Fintype ι] (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hKp : CoeffPreservationProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation vk K) {A₁ : Subalgebra vk.integer K} (hA₁ : GlobalPrincipalization.IsAffineChart A₁) {g : K}
    (hkeep : MapsCoeffsInto p.τ (A₁ : Set K)) (hsc : ScalesByUnit (A₁ : Set K) p.τ g) :
    MapsCoeffsInto (liftPresentation hPowerSeriesExtensionProperties i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N) :=
  mapsCoeffsInto_cubeChart_of_extends hKp i v N hQ p.N p.τ (liftPresentation hPowerSeriesExtensionProperties i v N hQ p).τ (isDeformationMap_liftPresentation_expansion hPowerSeriesExtensionProperties i v N hQ p)
    (liftPresentation_expansion_map hPowerSeriesExtensionProperties i v N hQ p) (liftPresentation_expansion_cubeVariable hPowerSeriesExtensionProperties i v N hQ p) hA₁ hkeep hsc

theorem isAlgebraicOn_liftPresentation_cubeChart [Fintype ι] (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hAB : CarrierBaseChange vk) (hKp : CoeffPreservationProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (p : LocalPresentation vk K) {A₀ A₁ : Subalgebra vk.integer K} (hp : p.IsAlgebraicOn A₀) (hA₀ : GlobalPrincipalization.IsAffineChart A₀)
    (h01 : A₀ ≤ A₁) {g : K} (hC : GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i A₁ g v N))
    (hkeep' : MapsCoeffsInto (liftPresentation hPowerSeriesExtensionProperties i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N)) :
    (liftPresentation hPowerSeriesExtensionProperties i v N hQ p).IsAlgebraicOn (cubeChartOfGenerator i A₁ g v N) :=
  hAB A₀ (cubeChartOfGenerator i A₁ g v N) ((i.restrictScalars vk.integer).comp A₀.val) p (liftPresentation hPowerSeriesExtensionProperties i v N hQ p) v hp hC
    (fun a => map_mem_cubeChartOfGenerator i A₁ g v N (h01 a.2))
    (inducesPresentation_liftPresentation hPowerSeriesExtensionProperties i v N hQ p (hKp.kalg hp).1 (hKp.kalg hp).2) (liftPresentation_expansion_cubeVariable hPowerSeriesExtensionProperties i v N hQ p)
    (by have := adjoin_range_union_range_eq_top i A₀ v N hQ hA₀.2.1; exact this) hkeep'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
