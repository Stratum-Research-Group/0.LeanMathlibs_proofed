import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GaussValueComparison
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable (k : Type u) [CommRing k]

theorem mem_boundaryMonoid_of_spanIn_eq {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K} {m m₁ : K}
    (hm : m ∈ boundaryMonoid π R) (heq : spanIn R {m} = spanIn R {m₁}) (hm1 : m₁ ∈ R) (h0 : m₁ ≠ 0) : m₁ ∈ boundaryMonoid π R :=
  ⟨hm1, h0, fun x hx => by obtain ⟨hxR, n, hn⟩ := hm.2.2 hx; exact ⟨hxR, n, heq ▸ hn⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
