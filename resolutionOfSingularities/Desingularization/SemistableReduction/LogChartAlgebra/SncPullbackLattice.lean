import Desingularization.SemistableReduction.LogChartAlgebra.MonomialLatticeTopOfSnc
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable (k : Type u) [Field k]

theorem strictNormalCrossings_pullback_iff_lattice_eq_top (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hNoFreeParametersOnStratum : LogCharts.NoFreeParametersOnStratum k) (hKr : KrullProperty k) (hCF : LogCharts.LogChartFaceGeneralization k)
    (hFP : RadicalOfFaceComplementIsPrime k) (hUnitExpMemUnitFaceGroup : LogCharts.UnitMonomialExponentMemUnitFaceGroup k) (hSI : LogCharts.SncIffMonoidFree k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
      ∀ R ∈ V, (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R ↔ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R = ⊤) := by
  intro K _ _ X π₀ V hGS R hR
  refine ⟨?_, ?_⟩
  · exact BoundaryComponents.monomialLattice_eq_top_of_snc hB hV hI hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial hCF hFP hGS hR
  · exact BoundaryComponents.snc_of_monomialLattice_eq_top hB hV hI hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial hNoFreeParametersOnStratum hKr hUnitExpMemUnitFaceGroup hSI hGS hR
end
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
