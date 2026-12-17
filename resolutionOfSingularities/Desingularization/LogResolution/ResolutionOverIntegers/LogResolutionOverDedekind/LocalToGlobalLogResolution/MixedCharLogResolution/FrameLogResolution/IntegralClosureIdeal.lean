import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherenceOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealIntegralClosureSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_span_pow (j₀ : IdealSheaf k K) (d : ℕ) (R : Subalgebra k K) :
    spanIn R (((Submodule.span R (j₀ R) ^ d : Submodule R K)) : Set K) = idealPow j₀ d R := by
  unfold spanIn idealPow
  rw [Submodule.span_eq]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealIntegralClosureSpan

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem integralClosureIdeal : IntegralClosurePowCoherent.{u} p := by
  intro K _ _ H _ _ j₀ hj₀ d
  have hfun : (fun R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K =>
      idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K))) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal (idealPow j₀ d) := by
    funext R
    rw [IdealIntegralClosureSpan.spanIn_span_pow]
    rfl
  refine ⟨?_, fun R _ => ?_⟩
  · rw [hfun]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms.isCoherentIdeal_integralClosureIdeal_of_isCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p)
      (((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p).ops hj₀ hj₀).2.2.1 d)
  · exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.integralClosureAxioms p).span (R := R)).2.2.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
