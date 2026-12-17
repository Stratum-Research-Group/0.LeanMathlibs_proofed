import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominatedPointDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section

section
variable {S : Scheme.{u}} [IsIntegral S]

end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_sectionsImage {U : S.Opens} {hη : genericPoint S ∈ U} {y : K} : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage M U hη ↔ ∃ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M U hη a = y := Iff.rfl

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

end
end
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageSupplement
