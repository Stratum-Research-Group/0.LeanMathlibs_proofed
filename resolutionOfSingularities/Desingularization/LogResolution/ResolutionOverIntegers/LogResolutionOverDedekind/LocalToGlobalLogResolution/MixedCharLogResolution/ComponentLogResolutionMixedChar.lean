import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogResolutionMixedCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.PowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem componentLogResolutionMixedChar : ComponentLogResolutionMixedChar.{u} :=
  MixedCharacteristic.componentLogResolutionMixedChar_of_realizable
    (fun p => haveI : Fact (ToricAdicCharts.HasToricAdicChartProperties (MixedCharacteristic.PowerSeriesBaseRing.{u} p)) := ⟨ToricAdicCharts.toricAdicChart_properties _⟩; ModelSchemeProperties.ModelRealizability.realizableOfModel p)
    (fun p => haveI : Fact (ToricAdicCharts.HasToricAdicChartProperties (MixedCharacteristic.PowerSeriesBaseRing.{u} p)) := ⟨ToricAdicCharts.toricAdicChart_properties _⟩; ModelSchemeProperties.ModelRealizability.realizableDivisorNormalization p)
    ModelSchemeProperties.ModelRealizability.realizableBaseChange
    (fun p _ => ModelSchemeProperties.ModelRealizability.existsLogResolutionTrivialOverSncOpen p)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
