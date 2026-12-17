import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RemoveComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupOpenInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExistenceOfSplitCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupOfSplitCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncSubfamilyOnSplitChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem sncOfSncForSubdivisorLogBlowup_of_splitCharts (h1 : ExistsSplitChartAt.{u} p) (h2 : ChartRestrictsToSubBoundaryOfCentredNonunit.{u} p) (h3 : BlowupPreservesSplitCharts.{u} p) (h4 : SncOfSncSubfamilyOnSplitChart.{u} p) :
    SncOfSncForSubdivisorLogBlowup.{u} p := by
  intro K _ _ _ F m D hF hD W V hW hVW hsnc S V₁ hlog R₁ hR₁ hR₁S
  obtain ⟨J, hJ, hJmono, hJcos, rfl⟩ := hlog
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hv := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hR₁' := hR₁
  obtain ⟨R, hR, j, hj, hj0, A₀, hA₀, hR₁A₀, hdom⟩ := hR₁
  have hl₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁A₀).1
  have hVv : IsNormalVariety V := isNormalVariety_of_open_in_model p K F hF W V hW hVW ⟨R, hR⟩
  have hOver : ∀ R' ∈ V, ∃ R₂ ∈ F.X, Dominates R' R₂ := by
    intro R' hR'
    obtain ⟨J0, -, rfl⟩ := hW
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hVW.1 hR'
    exact ⟨R0, hR0, hd⟩
  have hπ : ∀ R' ∈ V, ∀ R'' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLocalSubalgebra R'' → Dominates R'' R' →
      pullback F.X F.π R'' = spanIn R'' (pullback F.X F.π R') := by
    intro R' hR' R'' hl hd
    obtain ⟨R₂, hR₂, hd₂⟩ := hOver R' hR'
    exact pullback_eq_spanIn_of_dominates hv F.var F.π hR₂ hd₂ hl hd
  have hJsp : ∀ R' ∈ V, spanIn R' (J R') = J R' ∧ J R' ⊆ R' := by
    intro R' hR'
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R' hR'
    obtain ⟨S₀, -, hS₀A, -, hgen⟩ := hJ A hA hAV
    have hAR : A ≤ R' := (hB.spec_iff.1 hRA).2.1
    rw [hgen R' hRA]
    refine ⟨?_, ?_⟩
    · unfold spanIn; rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hAR (hS₀A hy)
      | zero => exact R'.zero_mem
      | add a c _ _ ha hc => exact R'.add_mem ha hc
      | smul r a _ ha => rw [Subalgebra.smul_def]; exact R'.mul_mem r.2 ha
  have hsub : ∀ i, {O | O ∈ D i ∧ R₁ ≤ O}.Subsingleton := fun i =>
    ((hsnc R hR).1.2 i).anti (fun O hO => ⟨hO.1, hdom.1.trans hO.2⟩)
  refine ⟨⟨?_, hsub⟩, hR₁S.2⟩
  by_cases hU : (1 : K) ∈ pullback F.X F.π R
  · have h1J : (1 : K) ∈ J R := by
      obtain ⟨-, n, hn⟩ := hJcos R hR hU
      rw [one_pow, (hJsp R hR).1] at hn; exact hn
    have hprinc : IsPrincipalAt J R := by
      refine ⟨1, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · have hxR : x ∈ R := (hJsp R hR).2 hx
        have : x = (⟨x, hxR⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [← (hJsp R hR).1]
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        exact Submodule.smul_mem _ _ (Submodule.subset_span h1J)
    have hRn : R ∈ normalizedBlowup V J := (hN.of_princ hVv hJ hR).2 hprinc
    have hNv : IsNormalVariety (normalizedBlowup V J) := (hN.var hVv hJ).1
    have heq : R₁ = R := hv.dom_eq hNv hR₁' hRn hl₁ ⟨le_rfl, subset_rfl⟩ hdom
    rw [heq]; exact (hsnc R hR).1.1
  · have hD' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F (removeComponents D S) := isDivisorData_removeComponents S hD
    have hsnc' : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) (removeComponents D S) R' :=
      fun R' hR' => ⟨isSncWithDivisors_removeComponents S (hsnc R' hR').1, (hsnc R' hR').2⟩
    obtain ⟨A, r₁, b, Q, Q₁, e, α₁, β₁, hA, hRA, -, hprod, ⟨T⟩, hbd, hCS, hαN, hcomp, hrad⟩ :=
      h1 K F (removeComponents D S) S hF hD' (disjoint_removeComponents D S) W V hW hVW hsnc' R hR hU
    have hDVR : ∀ i, ∀ O ∈ removeComponents D S i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ pullback F.X F.π O := by
      intro i O hO
      obtain ⟨hOX, hdvr, h1O⟩ := (hD'.1 i).2 O hO
      exact ⟨hdvr, Submodule.subset_span ⟨O, hOX, ⟨le_rfl, subset_rfl⟩, h1O⟩⟩
    obtain ⟨⟨T₁⟩, hbd₁⟩ := h2 K (pullback F.X F.π) (removeComponents D S) S A Q Q₁ e α₁ β₁ hprod T hbd ⟨R, hRA, hCS, hαN⟩ hDVR
      hcomp (disjoint_removeComponents D S) hrad
    obtain ⟨A', Q', Q₁', hR₁A', hprod', hT', hbd', hT₁', hbd₁'⟩ :=
      h3 K (pullback F.X F.π) (removeComponents D S) S V J hVv hJ (by rw [restrictDivisors_removeComponents]; exact hJmono) hJcos
        (fun R' hR' => (hsnc' R' hR').1) hπ (fun R' hR' => (hJsp R' hR').1) R A Q Q₁ e α₁ β₁ hR hA hRA hprod
        ⟨T⟩ hbd ⟨T₁⟩ hbd₁ hαN hCS.2.1 R₁ hR₁' hdom
    have hαN₁ : unitMonomial (fun i => e (Fin.castAdd b i)) α₁ ∈ nonUnitsIn R₁ := by
      rw [← unitMonomial_append_zero]; exact hdom.2 hαN
    have hS₁ : IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors (removeComponents D S) S)) R₁ := by
      rw [restrictDivisors_removeComponents]; exact hR₁S.1.1
    have := h4 K (pullback F.X F.π) (removeComponents D S) S A' R₁ Q' Q₁' e α₁ β₁ hprod' hT' hbd' hT₁' hbd₁' hR₁A' hαN₁ hS₁
    rwa [boundaryIdealWithDivisors_removeComponents] at this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem sncOfSncForSubdivisorLogBlowup_of_chartRestricts (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hsub : ChartRestrictsToSubBoundaryOfCentredNonunit.{u} p) : SncOfSncForSubdivisorLogBlowup.{u} p :=
  SplitChartBlowup.sncOfSncForSubdivisorLogBlowup_of_splitCharts p (SplitChartBlowup.existsSplitChartAt p) hsub (SplitChartBlowup.blowupPreservesSplitCharts p) (SplitChartBlowup.sncOfSncSubfamilyOnSplitChart p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
