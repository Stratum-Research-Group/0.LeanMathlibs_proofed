import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas NNReal

universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ValueEqOneOrPowLe (V : PerfectCompleteValuation p O) {C : Type w} [CommRing C] (φ : C →+* O) (f : C) (M : ℕ) : Prop :=
  ∀ c : C, V.v (φ c) = 1 ∨ V.v (φ c) ^ M ≤ V.v (φ f)

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
