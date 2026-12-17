import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ValuationCharts.ChartDefs
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem centerLocalization_centerSubalgebra_subset (B : Subalgebra k Ω) : centerLocalization (normValuation Ω) (centerSubalgebra (normValuation Ω) B) ⊆ centerSubalgebra (normValuation Ω) B := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hg
  obtain ⟨h1', hh1, h2, hh2, hh21, rfl⟩ := hh
  have h20 : h2 ≠ 0 := by
    rintro rfl
    simp at hh21
  have g20 : g2 ≠ 0 := by
    rintro rfl
    simp at hg21
  have hw : normValuation Ω h1' = 1 := by
    have key := h1
    rw [map_div₀, hh21, div_one] at key
    exact key
  have h10 : h1' ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1', mul_mem hg2 hh1,
    by rw [map_mul, hg21, hw, one_mul], ?_⟩
  field_simp

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
