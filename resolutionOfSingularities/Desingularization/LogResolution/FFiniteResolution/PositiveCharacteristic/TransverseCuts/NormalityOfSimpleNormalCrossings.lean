import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FFiniteReduction
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.GoodPointNormality
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem isNormal_of_isSimpleNormalCrossings (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NormalOfSncCoordinates k := by
  intro K _ _ R πR C hEss _
  obtain ⟨A, hAfg, hAfr, hRA⟩ := hEss
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.goodPointIsNormalOfFG_of_fFiniteCharPos k K (fun _ => πR) A R hAfg hAfr hRA
    ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite.forgetExpChar C⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
