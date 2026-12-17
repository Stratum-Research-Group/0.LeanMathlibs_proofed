import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions NNReal

universe u

def normalizedBlowupChart {k : Type u} [CommRing k] {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) {r : ℕ}
    (f : Fin (r + 1) → L) : Subalgebra k L :=
  normalization (Algebra.adjoin k ((A : Set L) ∪ Set.range fun i => f i / f 0))

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
