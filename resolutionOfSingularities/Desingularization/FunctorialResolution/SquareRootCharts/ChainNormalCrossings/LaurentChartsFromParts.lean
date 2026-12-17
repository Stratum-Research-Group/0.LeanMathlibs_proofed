import Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLifts
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularity
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.LaurentDescent.MultiLaurentLocalization
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowups
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.NormalCrossingsOverCharts
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LaurentChartsFromParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.laurent_chart_snc_of_parts (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartEquivChartAlgebra.{u}) (hF : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ArcsSncOverCharts.{u}) (hDe : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetIdealDescendsToChartAlgebra.{u}) (hKE : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLiftCompatibleWithChart.{u})
    (hKE' : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLiftFactorsThroughChart.{u}) (hXF : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalizedChartAlgebraFG.{u}) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LaurentChartSnc.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ' F ι Λ _ _ Ach ci cj hh J k₀ d
    s e hR hU1 hU2 hD hFF hP hYc mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu t₀ ht₀
  have hgnz : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K := hgu.mem_nonZeroDivisors
  obtain ⟨φ, hφ⟩ := hX k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu
  have hE := hKE A K Q 𝔈 IS hR.2.2.1 c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hgu
  have hE' := hKE' A K Q 𝔈 IS hR.2.2.1 c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hgu
  haveI := hft
  obtain ⟨Θ, hΘ⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.normalized_chart_laurent_decomposition k A K 𝔈 IS Q hR.2.2.2.2.2.2.1 s e (fun D hD' => (hD.1 D hD').1) c c' hc hc' ρ hXX g
  have hcomp : ∀ y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g,
      Θ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.normalizedBlowupChartAwayMap hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g y) =
        algebraMap (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g)
          (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g) (Fin 2 →₀ ℤ)) y := fun y =>
    (hΘ y (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.normalizedBlowupChartAwayMap hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g y) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.coe_normalizedBlowupChartAwayMap hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g y)).trans
      (_root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single (n := 2) y).symm
  obtain ⟨G, hG, hsub⟩ := hDe k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc
    cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz
  have hFR := (hF k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_of_tubeChartBlowups
    hP hYc mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg).1
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.exists_chartT_pow_mem_weightedFittingIdeal k hft 𝔈 IS Q hR s e hD hc hc'
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  have hmemPsi := _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.mem_jetIdealSet_image hc hc' S Ach J d ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g (fun _ => rfl) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hE hE'
    φ hφ hN
  obtain ⟨r₀, v, hr₀K, hTv, hvu⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.exists_chartT_eq_mul_unit hc hc' hc'𝔈 hu hXX
  have ht₀r : (t₀ : Localization.Away g) = algebraMap _ (Localization.Away g) r₀ := by
    apply _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.awayLiftToFractions_injective 𝔈 IS c c' hu g hgu
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.awayLiftToFractions_algebraMap, hr₀K]; exact ht₀
  have hTch : algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc') =
      _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.normalizedBlowupChartAwayMap hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g t₀ * algebraMap (Q.Chart hc hc') _ v := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.coe_normalizedBlowupChartAwayMap, ht₀r, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap, hTv]
    exact map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))) _ _
  haveI : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ (hXF k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2
      hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz)
  haveI : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g) :=
    isNoetherianRing_of_ringEquiv _ φ.symm
  refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.nSncOver_of_laurent_equiv (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.normalizedBlowupChartAwayMap hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g) Θ hcomp _ _
    (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.span_eq_map_span _ _ _ (fun φ' hφ' => ?_) (fun y hy => hmemPsi y hy)) _ t₀ _
    (hvu.map (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)))) hTch hFR
  refine (Ideal.span_le.2 ?_) (hsub φ' hφ')
  rintro r ⟨h, hhG, hr⟩
  have hyh : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu ((φ.symm h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g) :
      Localization.Away g) = (h : K) := by rw [← hφ, RingEquiv.apply_symm_apply]
  rw [← hyh] at hr
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChartDescent.embedding_relation_of_chart hc hc' ρ _ g (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hE hE' _ r hr]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (show _ ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d _ from hyh ▸ hG h hhG))

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LaurentChartsFromParts
