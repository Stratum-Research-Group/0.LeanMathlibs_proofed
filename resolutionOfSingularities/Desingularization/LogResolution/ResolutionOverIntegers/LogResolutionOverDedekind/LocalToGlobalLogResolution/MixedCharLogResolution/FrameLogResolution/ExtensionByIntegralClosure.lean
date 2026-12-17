import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialIntegralClosureIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem not_isUnit_natCast_residueChar : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
  intro hu
  have hmem : ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈
      IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters p]
    exact Ideal.subset_span (Set.mem_insert _ _)
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem hu

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem logBlowupOfOpenExtends_of_monomialExtendByClosure (hMC : MonomialExtendByClosure.{u} p) : LogBlowupOfOpenExtendsOnGoodChartSpace.{u} p := by
  intro K _ _ _ F m D V hV V' V'₁ hV' ⟨J, hJ, hJm, hJc, hV'₁⟩
  subst hV'₁
  have hIcl := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.integralClosureProperties.{u} p
  have hVv : IsNormalVariety V := hV.2.2.1
  have hsub : ∀ R ∈ V', spanIn R (J R) = J R := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hV'.2 R hR
    obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAV
    rw [hS R hRA, spanIn_spanIn]
  have hJ'i : IsCoherentIdeal V' (integralClosureIdeal J) := hIcl.idl hJ
  have hJ'm : ∀ R ∈ V', Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D (integralClosureIdeal J) R := fun R hR =>
    isMonomialAt_integralClosureIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) hIcl (chartMonomialExpansionProperties_powerSeriesBaseRing p) (Fact.out)
      (not_isUnit_natCast_residueChar p) ((hV.2.2.2.2 R (hV'.1 hR)).1) (hsub R hR) (hJm R hR) (hJc R hR)
  have hJ'c : IsCosupportedIn V' (integralClosureIdeal J) (pullback F.X F.π) := fun R hR =>
    (hJc R hR).trans (radicalIn_mono (fun x hx => hIcl.span.2.2.1 (Submodule.subset_span hx)))
  have hJ'cl : ∀ R ∈ V', idealIntegralClosure R (integralClosureIdeal J R) = integralClosureIdeal J R := fun R _ => hIcl.span.2.2.2
  obtain ⟨hC1, hC2, hC3, hC4⟩ := hMC K F D V V' hV hV' (integralClosureIdeal J) hJ'i hJ'm hJ'c hJ'cl
  refine ⟨normalizedBlowup V (extendByClosure V' (integralClosureIdeal J)), ⟨_, hC1, hC2, hC3, rfl⟩, ?_⟩
  rw [← ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p).res hVv hC1 hV').1,
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p).congr hC4]
  rcases V'.eq_empty_or_nonempty with h0 | hne
  · subst h0
    ext R₁
    simp [normalizedBlowup]
  · have hV'v : IsNormalVariety V' :=
      Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.openSubsetIsVariety.{u} p K V' V hVv hV' hne
    exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupCalculus.{u} p).icl hV'v hJ hJ'i
      (fun R _ => hIcl.span.2.2.2.symm)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
