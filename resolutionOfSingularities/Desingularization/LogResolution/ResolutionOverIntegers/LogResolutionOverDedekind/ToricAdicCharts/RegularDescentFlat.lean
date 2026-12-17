import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularityDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularFlatDescent

theorem isRegularLocalRingDescendsFlat : IsRegularLocalRingDescendsFlat.{u} := by
  intro A B _ _ _ _ _ _ _ _ hf hB
  haveI := hf
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom A B hB

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularFlatDescent
