import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.AbstractCriterion
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFinite
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctContractions
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.distinct_contractions_of_residue_chart_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb)
    (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) (hRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CoordinatesHaveDistinctDivisors V Λ kb := by
  classical
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH _ ιK hιK
  have hin := hRb K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK
  obtain ⟨hAC, hF1, hset, -, h1, -, h3⟩ := hH
  have hUP := h1.1.1
  obtain ⟨hLΦ, -, -, -, -, -, -, ⟨algΛ', hft, -⟩, hzp, hpz, -, -, -, -, -, -, -, -, -, -, hz, hreg, hrsp⟩ :=
    h1.1.1
  haveI : z.IsPrime := hzp
  haveI := hreg
  haveI hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  obtain ⟨hιbij, hιbbij, hftD, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCU, hRc, hRbc⟩ := hset
  obtain ⟨fo, hTb, -⟩ := h3
  have hWv := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.normalized_blowup_variety_and_point hBk hVk hNk D.Rb hCRb Tb hTb Rb hRbc.1).1
  have hin' : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z,
      ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b :=
    fun x hx => (hin x hx).elim fun b hb => ⟨b, hb.1⟩
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' with hφdef
  have hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom Rb ιK φ := by
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec Rb z ιK hin', fun x hu => ?_⟩
    obtain ⟨b, hb, hiff⟩ := hin x x.2
    have hφx : φ x = b := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_eq Rb z ιK hin' hb
    rw [hφx] at hu
    have hnon : (x : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb := fun h => (mem_maximalIdeal _).1 (hiff.1 h) hu
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isUnit_iff_inv_mem]
    by_contra hc
    exact hnon ⟨x.2, fun hU => hc ⟨hU.2.1, hU.2.2⟩⟩
  have hCUp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart V Λ kb hTC hAC K Kb jj F Fb red D T Tb hιbij hιbbij hftD hCR hRX hCRb hRbX hred hRC
    hπ hπb hMP P τP R Rb hCU hRc hRbc S' C' L Lb A' σ' z δ f₀ hUP
  have hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (p : S') z (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (p : S') z hpz
  have hdc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.distinct_abstract V hF1 M hkb hNF hVT hVk D hCRb L Lb hLΦ algΛ' hft (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hBz
    (by exact hrsp) ιK hιK Rb φ hφ _ hWv hRbc.1
    (fun z₂ τ₂ τQ₂ Rb₂ a b c d e f g => (hCUp z₂ τ₂ τQ₂ Rb₂ a b c d e f g).2)
  have hmem : ∀ (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (x : Rb), φ x ∈ Ideal.span {c} ↔
      ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (c * b) := by
    intro c x
    rw [Ideal.mem_span_singleton, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec Rb z ιK hin' x]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb]⟩
    · rintro ⟨b, hb⟩; exact ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.inj z hb⟩
  intro l hl l' hl' hiff
  exact hdc l hl l' hl' (Ideal.ext fun x => by
    rw [Ideal.mem_comap, Ideal.mem_comap, hmem, hmem]; exact hiff x x.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.finite_of_natCast_surjective (kb : Type u) [Field kb] [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) :
    Finite kb :=
  Finite.of_surjective (fun n : Fin p => ((n : ℕ) : kb)) (fun a => by
    obtain ⟨n, rfl⟩ := hkb a
    exact ⟨⟨n % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩, by simp [CharP.cast_eq_mod kb p n]⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.normalizationFinite_of_primeField (kb : Type u) [Field kb] [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.finite_of_natCast_surjective (p := p) kb hkb
  intro K _ _ _ A hA hF
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_perfectField kb hA hF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.distinct_contractions_of_residue_chart_le_of_charP (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb)
    (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) (hRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CoordinatesHaveDistinctDivisors V Λ kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.distinct_contractions_of_residue_chart_le V Λ kb M hkb hTC hBk hVk hNk (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.normalizationFinite_of_primeField (p := p) kb hkb) hVT hRb

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctContractions
