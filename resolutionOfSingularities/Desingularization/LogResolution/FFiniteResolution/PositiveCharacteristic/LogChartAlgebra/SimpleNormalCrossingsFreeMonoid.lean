import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonoidOrthantEquiv
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem sncIffFreeMonoid (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExpZero : MonomialUnitExponentEqZero k) : SncIffFreeMonoid k := by
  intro K _ _ π R hR C
  constructor
  · rintro ⟨C', hC'⟩
    exact MonomialUnits.exists_addEquiv_monoid_iff_nonneg_of_isPoint hMonomialDivEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExpZero hR C C' hC'
  · rintro ⟨f, hf⟩
    exact MonomialUnits.exists_logCoordinates_monoid_eq_orthant_of_addEquiv C f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
