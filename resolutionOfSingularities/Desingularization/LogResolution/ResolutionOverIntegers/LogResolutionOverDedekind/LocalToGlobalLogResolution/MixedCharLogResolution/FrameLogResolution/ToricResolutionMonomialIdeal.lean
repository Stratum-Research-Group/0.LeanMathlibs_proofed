import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionStarSubdivisions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupOpenInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncPrincipalOfSncBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

namespace ToricResolutionMonomial

theorem toricResolutionMonomialIdeal_of_logBlowupTrans (hLC : LogBlowupTrans.{u} p) (hTT : ToricResolutionLogBlowup.{u} p) (hK1 : LogBlowupPreservesGoodChartSpace.{u} p)
    (hL0 : SncPrincipalOfSncBoundary.{u} p) : ToricResolutionMonomialIdeal.{u} p := by
  have hNMO := normalizedBlowup_isOpen_in_model.{u} p
  have hPP := pullbackPrincipalAtPoint.{u} p
  intro K _ _ _ F m D W V hW hVW hG mm hmm hmono hcos
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hV : IsNormalVariety V := hG.2.2.1
  obtain ⟨hG₁, -⟩ := hK1 K F D V mm hG hmm hmono hcos
  have hV₁ : IsNormalVariety (normalizedBlowup V mm) := hG₁.2.2.1
  have hO : LiesOver (normalizedBlowup V mm) V := fun R' h => SimplicialReduction.exists_dominates_of_mem_normalizedBlowup h
  have hpr₁ : ∀ R ∈ normalizedBlowup V mm, IsPrincipalAt (pullback V mm) R := (hN.var hV hmm).2.2.1
  have hpi : IsCoherentIdeal (normalizedBlowup V mm) (pullback V mm) := (hI.pull_idl hV (StarShape.isOpenSubspace_self hV₁) hO hmm).1
  obtain ⟨V', ⟨m₂, hm₂, hmono₂, hcos₂, rfl⟩, hsnc', hkeep⟩ := hTT K F D (normalizedBlowup V mm) hG₁
  obtain ⟨hG', -⟩ := hK1 K F D (normalizedBlowup V mm) m₂ hG₁ hm₂ hmono₂ hcos₂
  obtain ⟨m', hm', hmono', hcos', he⟩ :=
    hLC K F D V (normalizedBlowup V mm) (normalizedBlowup (normalizedBlowup V mm) m₂) hG ⟨mm, hmm, hmono, hcos, rfl⟩ ⟨m₂, hm₂, hmono₂, hcos₂, rfl⟩
  obtain ⟨W', hW', hopen⟩ := hNMO K F hG.1 W V m' hW hVW hm' hcos'
  refine ⟨m', hm', hmono', hcos', fun R' hR' => ?_, fun R hR hsR hpR => ?_⟩
  · have hR'₂ : R' ∈ normalizedBlowup (normalizedBlowup V mm) m₂ := he ▸ hR'
    have hπR' : IsPrincipalAt (pullback F.X F.π) R' := ((hG'.2.2.2.2 R' hR'₂).2).2
    refine ⟨hL0 K F D hG.1 hG.2.1 W' hW' R' (hopen.1 hR') (hsnc' R' hR'₂) hπR', ?_⟩
    obtain ⟨R₁, hR₁, hd⟩ := SimplicialReduction.exists_dominates_of_mem_normalizedBlowup hR'₂
    have hpt : IsChartPoint R' := SimplicialReduction.isChartPoint_of_mem hG'.2.2.1 hR'₂
    have hsub : pullback V mm R₁ ⊆ R₁ := ToricExtensionLocalChart.idealSheaf_subset_of_isCoherentIdeal hV₁ hpi hR₁
    obtain ⟨g, hg⟩ := hPP K (normalizedBlowup V mm) (pullback V mm) hV₁ R₁ hR₁ R' hpt hd (hpr₁ R₁ hR₁) hsub
    exact ⟨g, by rw [← hI.pull_pull hV hV₁ hO (SimplicialReduction.isLocalSubalgebra_of_mem_normalizedBlowup hB hR'₂) ⟨R₁, hR₁, hd⟩]; exact hg⟩
  · have hR₁ : R ∈ normalizedBlowup V mm := (hN.of_princ hV hmm hR).2 hpR
    exact he ▸ hkeep R hR₁ hsR.1.1

end ToricResolutionMonomial

theorem toricResolutionMonomialIdeal_of_starSubdivision (hL : ChartToricBoundaryLocalProperties.{u} p) (hP1 : StarSubdivisionRemovesNonSimplicial.{u} p) (hP2 : StarSubdivisionLowersMeasure.{u} p)
    (hLC : LogBlowupTrans.{u} p) (hK1 : LogBlowupPreservesGoodChartSpace.{u} p) : ToricResolutionMonomialIdeal.{u} p :=
  ToricResolutionMonomial.toricResolutionMonomialIdeal_of_logBlowupTrans p hLC (toricResolutionLogBlowup_of_starSubdivisions hL hP1 hP2 hLC) hK1 (ToricResolutionMonomial.sncPrincipalOfSncBoundary p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
