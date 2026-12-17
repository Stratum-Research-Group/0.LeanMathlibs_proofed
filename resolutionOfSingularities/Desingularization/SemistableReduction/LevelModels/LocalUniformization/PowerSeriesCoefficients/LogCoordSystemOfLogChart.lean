import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SubstitutionCoefficientSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralPowerMultiple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogChartUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_isLogCoordSystem_and_iff_isLogTranslation (hTP : LogCharts.TaylorMapExistsUnique vk) (hLogCoordSeparatingBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) (c : LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformationMap τ₀ → (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀) := by
  intro K _ _ π y c hy hπ _
  exact exists_isLogCoordSystem_and_isLogTranslation_iff hTP hLogCoordSeparatingBasis hMonomialEqUnitMulTerm π y c hy hπ

theorem exists_isLogCoordSystem_of_isLogChart (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hTP : LogCharts.TaylorMapExistsUnique vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk)
    (hB : SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ τ₀ : PowerSeriesHom vk K (Fin r ⊕ Fin c ⊕ Fin d), MapsCoeffsInto τ₀ A ∧ ∀ R ∈ spec A, π R ⊆ R → IsLogCoordSystem π R (logCoords e y W) (logCoordIsMonomial r c d) τ₀ := by
  intro K _ _ π A r c d e Q y W a₀ hL
  exact exists_mapsCoeffsInto_isLogCoordSystem_of_isLogChart hLogChartTaylorExistsUnique hCG hTP hMonomialEqUnitMulTerm hB hK π A e Q y W a₀ hL

theorem forall_hasCoeffsIn_of_mem_normalization (hK : CoeffPreservationProperties vk) (hB : SpecLocalizationProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (A R z : Subalgebra vk.integer K), IsDeformationMap τ →
    IsPoint z → IsFractionSubalgebra A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ spec (GlobalPrincipalization.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f) := by
  intro K _ _ σ _ τ A R z hτ hz hA hAz hR hRz
  exact hasCoeffsIn_of_mem_normalization hK hB τ A R z hτ hz hA hAz hR hRz

theorem forall_coeff_subst_mem_span :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasCoeffsInWithoutConstant R c → ∀ d', coeff d' (subst c F) ∈
      span R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F} := by
  intro K _ _ σ σ' _ R c F hc d'
  exact coeff_subst_mem_span c F hc d'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
