import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveSpace
theorem noetherianSpace_projectiveSpaceOfDim (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) :
    TopologicalSpace.NoetherianSpace (projectiveSpaceOfDim R N) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper.isProper_projectiveSpace_toSpec R N
  have : IsLocallyNoetherian (projectiveSpaceOfDim R N) := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOfDim.toSpec R N)
  have : CompactSpace (projectiveSpaceOfDim R N) := QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceOfDim.toSpec R N)
  have : IsNoetherian (projectiveSpaceOfDim R N) := {}
  infer_instance
end ProjectiveSpace

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
