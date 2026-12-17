import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialLatticeOfSimpleNormalCrossings
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable (k : Type u) [Field k]

theorem isSimpleNormalCrossingsAt_iff_monomialLattice_eq_top (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParamsAtMonomialPoint : LogCharts.NoFreeParamsAtMonomialPoint k) (hKr : KrullProperty k) (hCF : LogCharts.LogChartFaceIsUnitFace k)
    (hFP : FaceRadicalIsPrime k) (hUnitExponentMemUnitFace : LogCharts.LogChartUnitExponentMemUnitFace k) (hSI : LogCharts.SncIffFreeMonoid k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
      ∀ R ∈ V, (IsSimpleNormalCrossingsAt (pullback X π₀) R ↔ monomialLattice V (pullback X π₀) R = ⊤) := by
  intro K _ _ X π₀ V hGS R hR
  refine ⟨?_, ?_⟩
  · exact BoundaryValuations.monomialLattice_eq_top_of_isSimpleNormalCrossingsAt hB hV hI hGC hCG hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hCF hFP hGS hR
  · exact BoundaryValuations.isSimpleNormalCrossingsAt_of_monomialLattice_eq_top hB hV hI hGC hCG hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hNoFreeParamsAtMonomialPoint hKr hUnitExponentMemUnitFace hSI hGS hR
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
