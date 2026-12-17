import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SeparatedDominatedUnique
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

variable (k : Type u) [CommRing k]

namespace BoundaryMonoidUnits

theorem isUnitIn_of_mem_boundaryMonoid_of_one_mem {L : Type u} [Field L] [Algebra k L] {π : IdealSheaf k L} {R : Subalgebra k L} {s : L}
    (hs : s ∈ boundaryMonoid π R) (h1 : (1 : L) ∈ π R) : IsUnitIn R s := by
  obtain ⟨hsR, hs0, hrad⟩ := hs
  obtain ⟨-, n, hn⟩ := hrad h1
  rw [one_pow] at hn
  obtain ⟨r, hr, e⟩ := NormalizationDenominators.mem_spanIn_singleton_iff.1 hn
  refine ⟨hsR, hs0, ?_⟩
  have hinv : s⁻¹ = r := (eq_inv_of_mul_eq_one_left e.symm).symm
  rw [hinv]
  exact hr

end BoundaryMonoidUnits

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
