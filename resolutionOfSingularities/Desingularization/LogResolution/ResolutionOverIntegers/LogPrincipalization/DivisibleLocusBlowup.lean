import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularSpecialFiberFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace NormalizationAtCenters

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isHomogeneousIdeal_zero (G : TorusGrading k K 0) {V : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hS, -, e⟩ := h A hA hAV
  exact ⟨S, hS, fun f _ => ⟨0, mem_piece_zero G f⟩, e⟩

end

end NormalizationAtCenters

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
