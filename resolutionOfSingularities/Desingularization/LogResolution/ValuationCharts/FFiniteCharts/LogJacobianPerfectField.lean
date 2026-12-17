import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PointsNearCoordinates
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldLiftNear
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logJacobian_and_point_properties_of_perfectField [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hM : MonomialProperties k Ω w)
    (hD : ExistsUniqueDualDerivations k Ω w) (hO : LocalUniformizationIffMonomialCharts k Ω w) (hG : ChartGroundedOfDenOverOrLE k Ω w) :
    LogJacUniqueMultiplicative k Ω w ∧ ExistsMonomialLogJac k Ω w ∧ ExpNegEpsBounds k Ω w ∧ UniformlyCloseOfGroundClose k Ω w ∧ ExistsUniquePointOfCoords k Ω w ∧ NearPointLipschitz k Ω w ∧ NearRestrictOfLE k Ω w ∧
      ExistsExtendNearOfLE k Ω w ∧ ExistsFieldLiftNear k Ω w :=
  have hJ' := logJacUniqueMultiplicative_of_charP p hD hM
  have hJ := existsMonomialLogJac_of_logJacUniqueMultiplicative hJ' hO hG
  have hL := nearPointLipschitz_of_chartCoordsSpanPBasis p hS hM
  have hB := existsExtendNearOfLE_of_chartCoordsSpanPBasis p hS hM hD
  ⟨hJ', hJ, expNegEpsBounds_of_chartCoordsSpanPBasis p hS hD hJ hJ', uniformlyClose_of_groundClose, existsUniquePointOfCoords_of_chartCoordsSpanPBasis p hS, hL, nearRestrictOfLE_of_nearPointLipschitz hL, hB,
    existsFieldLiftNear_of_existsExtendNearOfLE hB hL hJ'⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
