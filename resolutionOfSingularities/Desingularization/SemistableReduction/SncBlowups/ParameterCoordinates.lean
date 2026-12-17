import Desingularization.SemistableReduction.SncBlowups.LaurentMonomialFactorization
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.ResidueFieldEquiv
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularLocalRing
import Desingularization.SemistableReduction.LogChartAlgebra.HeightOneLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def parameterCoords {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) : Fin (C.r + C.c) → R :=
  Fin.append (fun i => ⟨C.e i, (e_mem_nonunits C hC i).1⟩) (fun l => ⟨C.y l, (y_mem_nonunits C l).1⟩)

theorem coe_comp_parameterCoords {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    ((↑) : R → K) ∘ parameterCoords C hC = Fin.append (fun i => (C.e i : K)) C.y := by
  funext m
  induction m using Fin.addCases with
  | left i => simp [parameterCoords, Fin.append_left]
  | right l => simp [parameterCoords, Fin.append_right]

theorem span_range_parameterCoords_eq_maximalIdeal {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) [IsLocalRing R] :
    Ideal.span (Set.range (parameterCoords C hC)) = maximalIdeal R := by
  have h1 := nonunits_eq_spanIn C hC
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.nonUnits_eq_image_maximalIdeal R, ← range_append, ← coe_comp_parameterCoords C hC, Set.range_comp,
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.spanIn_image_eq_image_span] at h1
  exact SetLike.coe_injective ((Set.image_injective.2 Subtype.coe_injective) h1).symm

theorem ringKrullDim_eq_latticeRank_add_numFreeParams (hDP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsPoint R)
    [IsLocalRing R] : ringKrullDim R = (C.r + C.c : ℕ) := by
  have hres := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.trdeg_residueField_eq R C.W C.res
  obtain ⟨h, d', hdim, hd', hsum⟩ := hDP K R (C.r + C.c + C.d) hR C.dim
  have hdd : d' = C.d := by
    rw [hres] at hd'; exact_mod_cast hd'.symm
  rw [hdim]; congr 1; omega

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
