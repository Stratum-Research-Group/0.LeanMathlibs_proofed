import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitPart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialValuationExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem exponentMonomial_mem (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ A :=
  T.emem q hq

theorem unitMonomial_mem_of_mem_spec (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) {q : Fin r → ℤ}
    (hq : q ∈ Q) : unitMonomial e q ∈ R := by
  obtain ⟨P, -, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (exponentMonomial_mem T hq)

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialValuationExistence
