import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormulaAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfRegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.GlobalDimensionFormula
open scoped BigOperators

section
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.dimension_formula (k : Type u) [Field k] : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, hed, het⟩ := _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, het], by omega⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.GlobalDimensionFormula
