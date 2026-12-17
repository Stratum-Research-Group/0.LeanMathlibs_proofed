import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialChartUniformization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

theorem localUniformizationIffMonomialCharts_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationIffMonomialCharts k Ω w :=
  localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (chartGroundedOfDenOverOrLE_of_charP p hk)

theorem localUniformizationOverGroundIff_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationOverGroundIff k Ω w :=
  localUniformizationOverGroundIff_of_chartIsRegularLocal p hk (chartGroundedOfDenOverOrLE_of_charP p hk) (chartIsRegularLocal_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
