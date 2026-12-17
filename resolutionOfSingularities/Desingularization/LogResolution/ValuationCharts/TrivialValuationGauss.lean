import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.ValuationCharts.GaussExtensionRank
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem fieldChartProperties_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : LocalUniformizationCharts.LogJacUniqueMultiplicative k Ω w ∧ LocalUniformizationCharts.ExistsMonomialLogJac k Ω w ∧ LocalUniformizationCharts.ExpNegEpsBounds k Ω w ∧ LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω w ∧
    LocalUniformizationCharts.ExistsUniquePointOfCoords k Ω w ∧ LocalUniformizationCharts.NearPointLipschitz k Ω w ∧ LocalUniformizationCharts.NearRestrictOfLE k Ω w ∧ LocalUniformizationCharts.ExistsExtendNearOfLE k Ω w ∧ LocalUniformizationCharts.ExistsFieldLiftNear k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField (w := w) p (LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP p hk) (LocalUniformizationCharts.monomialProperties_of_charP p hk) (LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk)
    (LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)) (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
