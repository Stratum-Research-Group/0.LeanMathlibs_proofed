import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LaurentMonomials.ModelSubalgebraCoordinates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace MonomialDenominators
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem laurentMonomial_mem {ι : Type} [Fintype ι] {u : ι → Ω} (F : IntermediateField k Ω) (hu : ∀ i, u i ∈ F)
    (a : ι → ℤ) : laurentMonomial u a ∈ F :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem zpow_mem_of_inv_mem {R : Subalgebra (groundValuationRing k w) Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hi _

theorem laurentMonomial_cast {r r' : ℕ} (h : r = r') (x : Fin r' → Ω) (a : Fin r' → ℤ) :
    laurentMonomial (fun i : Fin r => x (Fin.cast h i)) (fun i => a (Fin.cast h i)) = laurentMonomial x a := by
  subst h
  rfl

theorem hasMonomialDenominator_algebraMap {K : IntermediateField k Ω} {C : ValuationChart w K} {A : Subalgebra (groundValuationRing k w) Ω} {c : k} (hc : c ≠ 0) :
    C.HasMonomialDenominator A (algebraMap k Ω c) := by
  by_cases h1 : w (algebraMap k Ω c) ≤ 1
  · exact ValuationChart.HasMonomialDenominator.of_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one A h1)
  · refine ⟨algebraMap k Ω c⁻¹, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one A ?_, C.isMonomial_algebraMap (inv_ne_zero hc), ?_⟩
    · rw [map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.1 h1).le
    · rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      exact one_mem _

end MonomialDenominators

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
