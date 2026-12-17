import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidOrthantEquiv
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem sncIffMonoidFree (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k)
    (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hMonomialUnitExponentZero : MonomialUnitExponentZero k) : SncIffMonoidFree k := by
  intro K _ _ π R hR C
  constructor
  · rintro ⟨C', hC'⟩
    exact MonomialUnits.exists_addEquiv_monoid_eq_orthant hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR C C' hC'
  · rintro ⟨f, hf⟩
    exact MonomialUnits.exists_logCoord_monoid_eq_orthant_of_addEquiv C f hf

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
