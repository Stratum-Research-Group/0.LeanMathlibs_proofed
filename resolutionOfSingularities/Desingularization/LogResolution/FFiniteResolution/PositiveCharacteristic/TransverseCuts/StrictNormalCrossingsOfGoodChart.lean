import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.FaceClosureIdeal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
universe u

theorem strictNormalCrossingsProperties_of_goodChart {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hN : NormalOfSncCoordinates k) (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k)
    (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) (hMonomialDivEqUnitMulMonomial : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) : RegularParameterProperties k where
  normal := hN
  mem := fun C _ hC => nonUnitsIn_eq_spanIn_and_radicalIn_eq_prod C hC
  indep := fun C hE hC a b ha hb hx => coeffs_mem_nonUnitsIn_of_linearCombination_mem_sq hGC hLogChartTaylorMapExistsUnique C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC a b ha hb hx
  face := fun C hE hC A B => exists_closureIdeal_eq_spanIn_face_of_trdeg hDP C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC A B
  mono := fun C hE hC m hm h0 hπ => exists_isUnitIn_div_prod_pow_of_subset_radicalIn hMonomialDivEqUnitMulMonomial C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC m hm h0 hπ
  coord := fun C hE hC => exists_isEtaleCoordinates_allCoords hGC hLogChartTaylorMapExistsUnique C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
