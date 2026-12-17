import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.IdealNormOfProduct
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logOrderNumericalProperties_of_derivNormAndBallSupViaTaylor (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) : LogOrderNumericalProperties k := by
  intro K _ _ j F s J hs hJ w hw
  refine ⟨LogOrderNumericalProperties.iff_isLogRegularAtCenter_and_le_idealNorm L T hs hJ hw, fun hg => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := LogOrderNumericalProperties.numerical_properties_of_isLogRegularAtCenter L T hs hJ hw hg
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun g hπ hgq hpr => LogOrderNumericalProperties.mulIdeal_eq_mul_idealNorm_of_principal L FC T hs hJ hw hg hπ hgq hpr⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
