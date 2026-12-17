import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_isAdmissibleIdeal_isOpenSubspace_normalizedBlowup (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (j : ℕ) (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K j)
    (I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (m : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (hI : F.IsAdmissibleIdeal F.X I) (hVo : IsOpenSubspace V (normalizedBlowup F.X I)) (hne : V.Nonempty) (hinv : F.G.IsCoveredByHomogeneousCharts V) (hm : F.IsAdmissibleIdeal V m) :
    ∃ I', F.IsAdmissibleIdeal F.X I' ∧ IsOpenSubspace (normalizedBlowup V m) (normalizedBlowup F.X I') := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hI, rfl⟩
  obtain ⟨hJ', heq⟩ := hM.closeUp K j F (normalizedBlowup F.X I) V m hW hVo hne hinv hm
  obtain ⟨J'', d, hJ'', e, -⟩ := hM.normalizedBlowup_normalizedBlowup K j F I (extendByClosure V m) hI hJ'
  refine ⟨J'', hJ'', ?_⟩
  rw [e, hN.congr (fun R hR => (heq R hR).symm)]
  exact (hN.res (hM.var hW).1 hJ'.1 hVo).2

theorem logBlowupOpenInModel : LogBlowupOpenInModel.{u} p := by
  intro K _ _ F m D _ _ W V V₁ hW hVW hlog
  obtain ⟨J', hJ'i, -, hcos, rfl⟩ := hlog
  obtain ⟨I, hI, rfl⟩ := hW
  rcases V.eq_empty_or_nonempty with hE | hne
  · subst hE
    refine ⟨normalizedBlowup F.X I, ⟨I, hI, rfl⟩, ?_, ?_⟩
    · rintro R ⟨R0, hR0, -⟩
      exact hR0.elim
    · rintro R ⟨R0, hR0, -⟩
      exact hR0.elim
  · obtain ⟨I', hI', ho⟩ := exists_isAdmissibleIdeal_isOpenSubspace_normalizedBlowup p K 0 F I V J' hI hVW hne
      (NormalizationAtCenters.isCoveredByHomogeneousCharts_zero F.G hVW.2) ⟨hJ'i, NormalizationAtCenters.isHomogeneousIdeal_zero F.G hJ'i, hcos⟩
    exact ⟨_, ⟨I', hI', rfl⟩, ho⟩

theorem tubeLogBlowupEq : TubeLogBlowupEq.{u} p := by
  intro K _ _ _ F m D _ W V V₁ hW hVW hlog
  obtain ⟨J', hJ'i, -, hcos, rfl⟩ := hlog
  ext w
  constructor
  · rintro ⟨⟨hX, h1, R₁, hR₁, hc⟩, hL⟩
    obtain ⟨R, hR, hd⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR₁
    exact ⟨⟨hX, h1, R, hR, TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc hd⟩, hL⟩
  · rintro ⟨⟨hX, h1, R, hR, hc⟩, hL⟩
    obtain ⟨R', hR', hc'⟩ := TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p) hW hVW
      (NormalizationAtCenters.isCoveredByHomogeneousCharts_zero F.G hVW.2) ⟨hJ'i, NormalizationAtCenters.isHomogeneousIdeal_zero F.G hJ'i, hcos⟩ hL.1 hR hc
    exact ⟨⟨hX, h1, R', hR', hc'⟩, hL⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
