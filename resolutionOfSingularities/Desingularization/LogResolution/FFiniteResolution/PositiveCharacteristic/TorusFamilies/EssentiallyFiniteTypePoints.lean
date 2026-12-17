import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable {k : Type u} [Field k]

theorem essFiniteType_of_isPoint (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (hR : IsPoint R) :
    Algebra.EssFiniteType k K := by
  obtain ⟨-, -, -, -, hfr, -, hft⟩ := hB.pt hR
  haveI := hfr
  haveI := hft
  haveI : Algebra.EssFiniteType R K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  exact Algebra.EssFiniteType.comp k R K

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
