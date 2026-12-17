import Desingularization.SemistableReduction.CubeCharts.CubePointChart
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.AffineChartsOfNormalizedBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsCubePointChart (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hGE : GaussExtensionProperties k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k)
    (hUM : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBallOfUnitRadius k) (hQ : CubePointLiesOverUniquePoint k) (hRS : RegularChartLogCoordCorrespondence k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin hns X A₁ i₁ v η₁ κ hcube hg hκ1 hκ2
  obtain ⟨s, R, hs, hR, hP0, hPd, hPH⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_isModelCenter_isPrincipalAt_factors hL hFL hC hGC hin X hcube hg
  obtain ⟨-, hG, hnm⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussPoint_and_idealNorm_eq_exp_neg_one_of_isCube hFL hGC hin X hcube hg
  obtain ⟨RX, px, hRX, hcX, hpx, -, hπ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_homogeneous_generator_boundaryIdeal hL A₀ hin.mem.1
  obtain ⟨R₁, RX', px', hR₁, hdR, hc₁, hRX', hcX', hhom', hne', hπ', hπR', hRXR₁', hw, hlocR⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_chart_data_of_isModelCenter hL hQ hcube hg.1 hin.mem.1 hR
  have hπR := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.uniformizerIdeal_eq_spanIn_image_of_isCube hL hQ hcube hg.1 hRX hcX hπ hR₁ hc₁ hlocR hdR
  obtain ⟨l, hword, hlT⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_wordAt_of_dominates A₁ hR₁ hdR
  obtain ⟨r, hr⟩ := hin.ne
  have hfrac : SpansFractionField η.R := (hL.base.pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPoint_of_mem hL A₀.F.var hin.mem.1.1)).2.2.1
  obtain ⟨ζ, hζ, -⟩ := hGE.ex ic μ r η ⟨hin.cube.indep, hin.cube.gen⟩ hfrac
    (fun b => lt_trans (Real.exp_pos _) (hin.rng r hr b).1)
  have hnu : ∀ q ∈ l, ¬ Desingularization.LogRegularModels.IsUnitIn R q.T ∧ q.T ∈ R := by
    intro q hq
    obtain ⟨l', hl', h2⟩ := hword
    obtain rfl : l = l' := (List.cons.inj hl').2
    obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_right h2 hq
    exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.not_isUnitIn_T_of_isCube hL hQ hC hUM hGC hin hns hr hζ hcube hg.1 hR.2 hm hqm, hlT q hq⟩
  refine ⟨s, R, px, l, hs, hR, hπR, hword, hP0, hPd, hG, by rw [hnm]; exact Real.exp_lt_one_iff.2 (by norm_num),
    hnu, hpx, fun a => hdR.1 (hw a).1, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_isAffineChart_of_mem_normalizedBlowup hL A₁ hs.1 hR.1, fun γ => ?_⟩
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_and_isLocalizationOf_cellChart hL hQ hRS hGE hGC hin X hcube hg (κ γ) γ (hκ1 γ) (hκ2 γ) hs hR (hPH γ) hRX hcX hπ
end Desingularization.SemistableReduction.CubeTranslations
