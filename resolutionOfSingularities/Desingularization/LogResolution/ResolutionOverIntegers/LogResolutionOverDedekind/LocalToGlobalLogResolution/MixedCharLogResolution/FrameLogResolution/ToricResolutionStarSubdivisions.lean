import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SimplicialStrata
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem toricResolutionLogBlowup_of_starSubdivisions {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hL : ChartToricBoundaryLocalProperties.{u} p) (hP1 : StarSubdivisionRemovesNonSimplicial.{u} p)
    (hP2 : StarSubdivisionLowersMeasure.{u} p) (hC : LogBlowupTrans.{u} p) : ToricResolutionLogBlowup.{u} p := by
  intro K _ _ _ F nD D V hG
  obtain ⟨V₁, hb₁, hG₁, he, hs₁⟩ := ToricResolutionSimplicial.exists_logBlowup_minNonSimplicialStrata_eq_empty hL hP1 hC F D _ V rfl hG
  have hst := isSimplicial_of_minNonSimplicialStrata_eq_empty (hL.strata K F D V₁ hG₁) he
  obtain ⟨V', hb, hs, hp⟩ := ToricResolutionSimplicial.exists_logBlowup_isSncAt_of_isSimplicial hP2 hC F D _ V₁ rfl hG₁
    (fun R hR => ToricResolutionSimplicial.isSimplicial_of_isSimplicial_strata hL F D hG₁ hst hR)
  refine ⟨V', hC K F D V V₁ V' hG hb₁ hb, hs, ?_⟩
  intro R hR hsR
  exact hp R (hs₁ R hR hsR) hsR

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
