import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.MatchedRegularParameters
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.RegularityOfEmbeddings
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltRegularityFromUntilt
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_snc_data_of_conditions (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O]
    (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterIsNormalLocal V Λ kb) (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb) (huo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UniquePrimeOverMaximal V Λ kb) (hdc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CoordinatesHaveDistinctDivisors V Λ kb)
    (hemb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsValuationEmbedding V Λ kb) (hfs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldFiniteSeparable V Λ kb) (hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.EmbeddingOfLocalizedQuotientUnique V Λ kb) (hpiR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UntiltPullbackGeneratedByMonomial V Λ kb)
    (hpiRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltPullbackGeneratedByBoundary V Λ kb) (hnl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuesMatchOnRegularParameters V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset hsnc S' _ C' L Lb A' σ' z δ f₀ Del μ h1 h2 h3
  have hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsJacobianChartSetting V F Fb red D T Tb P τP R Rb C' L Lb A' σ' z δ f₀ Del μ := ⟨hAC, hF1, hset, hsnc, h1, h2, h3⟩
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.isDomain_valuationRing V
  obtain ⟨-, -, -, -, -, -, hσΦ, hft, -, hpz, -, -, -, -, -, -, -, -, -, ⟨hAR, hRloc, hRreg, hRrsp⟩, hz, hreg,
    hrsp⟩ := h1.1.1
  letI := hz
  haveI := hreg
  haveI hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  obtain ⟨-, hbij, -, -, -, hch, -, -, -, -, -, -, -, -, hTC⟩ := hset
  obtain ⟨hz2, hker, -⟩ := h2.2
  obtain ⟨ιK, hιK⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_compatible_fraction_field_embedding D C' L z hbij hch hker
  obtain ⟨i1, i2, i3, i4⟩ := hloc K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH
  have hDR : D.Rb ≤ Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.le_of_mem_normalized_blowup hTC.1
  obtain ⟨ιC, hιC⟩ := hemb K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH
  have hπ : ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, IsUnit w ∧ ιK ((⟨(D.πRb : Kb), hDR D.πRb.2⟩ : Rb) : Kb) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (∏ l, C'.coord l ^ C'.α l) * w) := by
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z L.wπ, L.wπ_unit.map _, ?_⟩
    have e1 := hιK D.πRb _ D.hπb
    rw [e1, L.hπ, map_mul]
  obtain ⟨hTRD, hRbreg, x0, hx0, hx0w, hx0π⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_regularity_of_embeddings V hAC D C' L z hpz Rb ιK hιK
    (hin K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK)
    (huo K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK)
    (hdc K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK) ιC hιC
    (hfs K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK)
    (hone K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK ιC)
    hbij hDR hft hreg hrsp _ hπ
  exact ⟨⟨hDR D.πRb.2, hTRD⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.matched_regular_parameters_of_values V F Fb D T Tb R Rb C' A' σ' hAR hRreg hRrsp hRbreg x0 hx0
    (hpiR K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH) ⟨(D.πRb : Kb), hDR D.πRb.2⟩
    (hpiRb K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH) hx0π
    (hnl K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK (fun l => (x0 l : Kb))
      (fun l => (x0 l).2) hx0w)⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltRegularityFromUntilt
