import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentPreimageGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem preimageIdealIsCoherent : PreimageIdealIsCoherent.{u} p := by
  intro K _ _ _ h _ MM hMM A hA hAW
  by_cases hAO : A ≤ h.O
  · exact ComponentPreimageGenerators.exists_finite_generators_componentPreimage_of_le h hA hAW hAO hMM
  · exact ⟨{1}, Set.finite_singleton 1, by simp [A.one_mem], ⟨1, rfl, one_ne_zero⟩,
      ComponentPreimageGenerators.componentPreimage_eq_spanIn_one_of_not_le h hAO _⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
