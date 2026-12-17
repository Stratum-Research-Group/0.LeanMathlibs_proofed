import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

def ExistsTorusVarietyWithSameBoundary (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra κ K] {j : ℕ} (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety κ K j),
  ∃ F' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary κ K j, F'.X = F.X ∧ F'.π = F.π ∧ ∀ l, F'.G.pc l = F.G.pc l

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
