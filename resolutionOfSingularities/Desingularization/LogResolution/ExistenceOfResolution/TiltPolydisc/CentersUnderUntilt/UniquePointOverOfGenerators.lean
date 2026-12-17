import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartInLocalRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.LocalMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFinite
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfGenerators
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.finite_of_natCast_surjective (kb : Type u) [Field kb] [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : Finite kb := by
  refine Finite.of_surjective (ZMod.castHom (dvd_refl p) kb) fun a => ?_
  obtain ⟨n, rfl⟩ := hkb a
  exact ⟨n, map_natCast _ n⟩

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.unique_point_over_of_generators (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UniquePrimeOverMaximal V Λ kb := by
  classical
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH hzI ιK hιK Q hQp hQ y
  haveI : Finite kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.finite_of_natCast_surjective kb hkb
  have hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_perfectField kb
  have hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativeCriterion_of_integralClosureProperties kb hBk (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms kb hBk)
  have hin := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residue_chart_le_local_ring_of_tubes V Λ kb hkb hBk hVk hNk hTC K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ
    hH ιK hιK
  obtain ⟨i1, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_center_normal_local V Λ kb hBk hVk hNk K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ'
    z δ f₀ Del μ hH
  obtain ⟨hAC, hF1, hset, -, h1, -, h3⟩ := hH
  have hpack := h1.1
  obtain ⟨-, -, -, -, -, -, -, -, hzp, hpz, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -⟩, hz0, hreg, hrsp⟩ := hpack.1
  haveI := hzp
  haveI : IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := hreg
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  have hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart_conditional V Λ kb hTC hF1
  have hset' := hset
  obtain ⟨-, -, -, -, -, hchRb, -, -, -, -, -, -, -, -, hTC'⟩ := hset'
  obtain ⟨fo, hTb, -⟩ := h3
  obtain ⟨G₀, hG₀c, q, hq, hRq⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.normalized_blowup_variety_and_point hBk hVk hNk D.Rb hchRb Tb hTb Rb hTC'.1).2
  haveI := hq
  have hGR : G₀ ≤ Rb := by rw [hRq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt G₀ q
  have hRloc : ∀ x ∈ Rb, ∃ g ∈ G₀, ∃ d ∈ G₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb d ∧ x * d = g := by
    intro x hx
    rw [hRq] at hx ⊢
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ x).1 hx
    exact ⟨a, a.2, b, b.2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff _ _ b).2 hb,
      div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb)⟩
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))) :=
    IsFractionRing.injective _ _
  have hin' : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap _ (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b :=
    fun x hx => let ⟨b, hb, _⟩ := hin x hx; ⟨b, hb⟩
  have hφsp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.algebraMap_toLocal Rb hinj ιK hin'
  have hnu : ∀ x : Rb, (x : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin' x ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) :=
    fun x => by
      obtain ⟨b, hb, hiff⟩ := hin x x.2
      rw [hiff, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal_eq Rb hinj ιK hin' hb]
  have hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom Rb ιK (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin') := by
    refine ⟨hφsp, fun x hu => ?_⟩
    by_contra hx
    have : x ∈ maximalIdeal Rb := (mem_maximalIdeal _).2 hx
    exact (mem_maximalIdeal _).1 ((hnu x).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_maximalIdeal_iff Rb x).1 this)) hu
  have hBz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (p : S') z hpz
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.unique_point_over_of_untilt_centers V hAC hF1 M hCU hNF hVT hkb hset hpack (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hBz hrsp ιK hιK
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin') hφ G₀ hG₀c.1 hGR hRloc
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_iff_mem_maximalIdeal Rb hinj (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) ιK hin' hU Q hQp hQ y

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfGenerators
