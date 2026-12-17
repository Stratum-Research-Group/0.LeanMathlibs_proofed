import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LiftsOnBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable (k : Type u) [CommRing k]

theorem idealNorm_congr {K : Type u} [Field K] [Algebra k K] {W : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R)
    (x : LocalSeminorm k K) : idealNorm W I x = idealNorm W J x := by
  unfold idealNorm
  congr 1
  ext s
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [h R hR], rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
