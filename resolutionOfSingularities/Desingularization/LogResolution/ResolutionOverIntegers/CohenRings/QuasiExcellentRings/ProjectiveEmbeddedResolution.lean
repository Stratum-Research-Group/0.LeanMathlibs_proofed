import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveOverBaseProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.AffineBlowupProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace QuasiProjective

theorem isQuasiProjectiveOver_of_isProjectiveOver {X : Scheme.{u}} {R : Type u} [CommRing R]
    {f : X ⟶ Spec (CommRingCat.of R)} (h : IsProjectiveOver f) : IsQuasiProjectiveOver f := by
  obtain ⟨N, j, hj, hjf⟩ := h
  exact ⟨N, j, inferInstance, hjf⟩

end QuasiProjective

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
