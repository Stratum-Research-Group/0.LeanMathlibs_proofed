import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalMonomialRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem integrallyClosedMonomialOfPrincipal_of_monomialExpansion (hE : MonomialExpansionPersists.{u} p) : IntegrallyClosedMonomialOfPrincipalOnLogBlowup.{u} p := by
  intro K _ _ _ F m D hOK hDD W V hW hVW hsnc J hJ hcos hicl V₁ hBlowupMonomial hpr R hR
  have hGS : IsGoodChartSpace p F D V := goodSetOfSncOpenInModel_of_toricAdicChart p K F D hOK hDD W V hW hVW ⟨R, hR⟩ hsnc
  have hVv : IsNormalVariety V := hGS.2.2.1
  obtain ⟨J₀, hJ₀, -, -, hV₁⟩ := id hBlowupMonomial
  subst hV₁
  have hI : IsCoherentIdeal (normalizedBlowup V J₀) (pullback V J) := pullback_isCoherent_on_blowup_faithful p K V J₀ J hVv hJ₀ hJ
  have hmono : ∀ R₁ ∈ normalizedBlowup V J₀, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D (pullback V J) R₁ :=
    fun R₁ hR₁ => (PrincipalMonomialIdeal.isMonomialAt_and_subset_radicalIn_of_isPrincipalAt p F hGS hJ hcos hR₁ (hpr R₁ hR₁)).1
  have hcos₁ : IsCosupportedIn (normalizedBlowup V J₀) (pullback V J) (pullback F.X F.π) := fun R₁ hR₁ =>
    (PrincipalMonomialIdeal.isMonomialAt_and_subset_radicalIn_of_isPrincipalAt p F hGS hJ hcos hR₁ (hpr R₁ hR₁)).2
  have hpush := monomialDirectImage_of_monomialExpansionPersists p hE K F D V (normalizedBlowup V J₀) hGS hBlowupMonomial (pullback V J) hI hmono hcos₁ R hR
  have heq : J R = {f | f ∈ R ∧ ∀ R₁ ∈ normalizedBlowup V J₀, Dominates R₁ R → f ∈ pullback V J R₁} := by
    ext f
    constructor
    · intro hf
      have hfp : f ∈ pullback V J R :=
        Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
      refine ⟨BoundaryIdealNonUnits.pullback_subset hVv hJ R hfp, fun R₁ _ hd => ?_⟩
      exact Submodule.subset_span ⟨R, hR, hd, hf⟩
    · rintro ⟨hfR, hf⟩
      rw [← hicl R hR]
      exact valuativeCriterionIntegralClosure p K V J₀ J hVv hJ₀ hJ R hR f hfR hf
  first
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at hpush ⊢)
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hpush ⊢)
  rw [heq]
  exact hpush

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
