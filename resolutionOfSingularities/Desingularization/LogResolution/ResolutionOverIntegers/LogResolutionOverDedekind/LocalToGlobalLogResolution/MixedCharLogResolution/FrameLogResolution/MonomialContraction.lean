import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem monomialContraction_of_toricAdicChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [h : Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ClassSumNotMemNonunitMonomialIdeal.{u} p := by
  intro K _ _ _ A A' r Q Q' e α β T T' hQQ' hA' R hR R' hR' hRR' hαR' s hh hEx c q₀ hq₀ hcs hc
  exact h.out.unit p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K A A' Q Q' e α β (ResidueCharacteristic.not_isUnit_residueChar p) T T' hQQ' hA'
    R hR R' hR' hRR' hαR' s hh hEx c q₀ hq₀ hcs hc

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
