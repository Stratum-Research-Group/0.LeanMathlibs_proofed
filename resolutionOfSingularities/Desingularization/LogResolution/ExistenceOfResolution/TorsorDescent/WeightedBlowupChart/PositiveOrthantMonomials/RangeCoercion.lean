import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.RangeCoercion
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coeRange {A' : Subalgebra k K} (Φ : S →+* A') : Set K := {x | ∃ t, (Φ t : K) = x}

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.RangeCoercion
