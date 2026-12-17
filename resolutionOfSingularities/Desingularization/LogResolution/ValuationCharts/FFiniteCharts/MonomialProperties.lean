import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.RegularChartRing
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DualDerivations
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DominatedMonomials
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

theorem monomialProperties_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : MonomialProperties k Ω w :=
  monomialProperties_of_coordIdealIsPrime (coordIdealIsPrime_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
