import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.StableUnderFiniteType

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem isQuasiExcellentRing_of_isQuasiExcellentCommRing {A : Type u} [CommRing A] (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.IsQuasiExcellentCommRing A) :
    IsQuasiExcellentRing A := h

theorem finiteTypeQuasiExcellentTheorem_of_finiteTypeIsQuasiExcellentOfFrobeniusFinite (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.FiniteTypeIsQuasiExcellentOfFrobeniusFinite.{u}) :
    FiniteTypeQuasiExcellentTheorem.{u} := h

theorem residueFieldFiniteGenerationTheorem_of_residueFieldFinitelyGenerated (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.ResidueFieldFinitelyGenerated.{u}) :
    ResidueFieldFiniteGenerationTheorem.{u} := h

theorem fFiniteFiniteGenerationTheorem_of_frobeniusFiniteStableUnderFiniteType (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.FrobeniusFiniteStableUnderFiniteType.{u}) :
    FFiniteFiniteGenerationTheorem.{u} := h

theorem singularLocusClosedTheorem_of_isClosedSingularLocusOfFiniteType (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.IsClosedSingularLocusOfFiniteType.{u}) : SingularLocusClosedTheorem.{u} :=
  fun X _ hX => h X X (𝟙 X) hX

theorem hasFFiniteResidueFieldAt_of_hasFrobeniusFiniteResidueFields {X : Scheme.{u}} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasFrobeniusFiniteResidueFields X) (x : X) :
    HasFFiniteResidueFieldAt X x :=
  h x

theorem completeDVRQuasiExcellentTheorem_of_quasiExcellentOfFiniteTypeCompleteDVR (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.QuasiExcellentOfFiniteTypeCompleteDVR.{u}) :
    CompleteDVRQuasiExcellentTheorem.{u} := h

end Desingularization
