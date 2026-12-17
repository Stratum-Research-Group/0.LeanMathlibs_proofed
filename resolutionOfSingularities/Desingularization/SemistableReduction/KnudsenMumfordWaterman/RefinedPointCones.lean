import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPointCoordinates
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RefinedPointLevels

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem refinedPointsGenerateSimplexCone (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) : RefinedPointsGenerateSimplexCone := by
  intro n r D hD i ρ hρ
  classical
  apply Set.Subset.antisymm
  · exact finiteCone_subset_of_forall_mem fun v hv => (mem_filter.1 hv).2
  · apply finiteCone_subset_of_forall_mem
    intro a ha
    have heA := smul_vertex_mem_refinedPoints hMarkedPointDecompOnSimplex hD hρ ha
    have he1 : (1 : ℚ) ≤ D.e := by exact_mod_cast hD.epos
    have he' : (D.e : ℚ) ≠ 0 := by positivity
    have heB : (D.e : ℚ) • a ∈ (D.A' i).filter (fun p => p ∈ finiteCone ρ) :=
      mem_filter.2 ⟨heA, smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset ha)⟩
    have hrw : a = (1 / (D.e : ℚ)) • ((D.e : ℚ) • a) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ he', one_smul]
    rw [hrw]
    exact smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset heB)

end Desingularization.SemistableReduction.RationalConeComplexes
