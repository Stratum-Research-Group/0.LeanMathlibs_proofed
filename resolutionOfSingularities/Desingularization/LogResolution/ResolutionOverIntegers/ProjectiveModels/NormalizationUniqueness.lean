import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Normalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness

instance instSubsingletonSpecFunctionField
    (Y : Scheme.{u}) [IsIntegral Y] : Subsingleton (Spec Y.functionField) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum Y.functionField))

theorem genericPoint_mem_of_mem {Y : Scheme.{u}} [IrreducibleSpace Y] {U : Y.Opens} {x : Y} (hx : x ∈ U) :
    genericPoint Y ∈ U :=
  ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness
