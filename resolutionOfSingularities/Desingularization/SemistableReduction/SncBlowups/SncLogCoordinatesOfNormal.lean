import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties Desingularization.NormalCrossings.CoordinateIdeals
universe u

theorem sncLogCoordProperties_of_isNormal {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hN : SncLogCoordIsNormal k) (hDP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k)
    (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hLogChartTaylorExistsUnique : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k) (hMonomialDivisorUnitMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) : SncLogCoordProperties k where
  normal := hN
  mem := fun C _ hC => coords_mem_and_nonunits_eq_and_radical_eq C hC
  indep := fun C hE hC a b ha hb hx =>
    coeffs_mem_nonUnits_of_sum_mem_sq hGC hLogChartTaylorExistsUnique C (isPt_of_essPt_of_normal hE (hN C hE hC)) hC a b ha hb hx
  face := fun C hE hC A B => exists_face_point_trdeg_eq hDP C (isPt_of_essPt_of_normal hE (hN C hE hC)) hC A B
  mono := fun C hE hC m hm h0 hπ =>
    exists_isUnitIn_div_prod_monomialBase_pow hMonomialDivisorUnitMonomial C (isPt_of_essPt_of_normal hE (hN C hE hC)) hC m hm h0 hπ
  coord := fun C hE hC => exists_derivations_isEtaleCoordinates hGC hLogChartTaylorExistsUnique C (isPt_of_essPt_of_normal hE (hN C hE hC)) hC

end Desingularization.SemistableReduction.SingularLocusIdeals
