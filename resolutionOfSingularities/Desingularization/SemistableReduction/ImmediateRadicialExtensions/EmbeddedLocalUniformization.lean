import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyOfNonAbhyankar
universe u
namespace Desingularization.SemistableReduction

theorem AlgClosedValuedFields.hasPolynomialFamilyOfNotAbhyankar_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar k :=
  AlgClosedValuedFields.FramesAndTaylorMaps.hasPolynomialFamily_of_notAbhyankar k p

theorem strong_embedded_local_uniformization : ForallFieldOfPrimeChar.{u} fun k _ _ n => HasMonomialChartUniformizationOfTrdegLE k n :=
  fun k _ _ p _ _ n => AlgClosedValuedFields.valuedFunctionFieldsTrdegLE_of_hasPolynomialFamily p (AlgClosedValuedFields.hasPolynomialFamilyOfNotAbhyankar_of_perfect k p) n

end Desingularization.SemistableReduction
