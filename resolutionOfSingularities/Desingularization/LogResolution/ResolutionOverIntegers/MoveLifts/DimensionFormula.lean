import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WeightedHomogeneousPolynomials
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.CoordinateEvaluation
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra

universe u

theorem dimensionFormula (k : Type u) [Field k] : DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, hed, het⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, het], by omega⟩

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame
