import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodSetOfToricAdicChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupEmpty
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem normalizedBlowup_empty {k K : Type u} [CommRing k] [Field K] [Algebra k K] (J : IdealSheaf k K) :
    normalizedBlowup (∅ : PointSpace k K) J = ∅ := by
  ext R'
  simp only [normalizedBlowup, Set.mem_empty_iff_false, false_and, exists_false]
  exact Iff.rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupEmpty

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem logBlowupCompOnSnc_of_logBlowupTrans (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]
    (hL : LogBlowupTrans.{u} p) : LogBlowupCompOnSnc.{u} p := by
  intro K _ _ _ F m D hF hD W V hW hV hS V₁ V₂ h1 h2
  rcases V.eq_empty_or_nonempty with hE | hne
  · subst hE
    obtain ⟨J, hJ, hJm, hJc, rfl⟩ := h1
    obtain ⟨J', -, -, -, rfl⟩ := h2
    refine ⟨J, hJ, hJm, hJc, ?_⟩
    rw [NormalizedBlowupEmpty.normalizedBlowup_empty, NormalizedBlowupEmpty.normalizedBlowup_empty]
  · exact hL K F D V V₁ V₂ (goodSetOfSncOpenInModel_of_toricAdicChart p K F D hF hD W V hW hV hne hS) h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
