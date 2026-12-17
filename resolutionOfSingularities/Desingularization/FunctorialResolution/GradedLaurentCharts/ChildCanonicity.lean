import Desingularization.FunctorialResolution.GradedLaurentCharts.CanonicalSquareNorms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildFlatness
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildLocalization
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetupExists
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChildCanonicity
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartNodes_canonical_under_base_change : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw _ CI Dom cidx Dset A' _ _ _ P' _ hkA' φ₁ φ₂ hφ₁ hφ₂ a ha B N N' D hD hN hN' hCan
    F F' hF hF'
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartNodes_canonical_under_square_list k A r hkA Sj IW pw CI Dom cidx Dset A' P' hkA' φ₁ φ₂ hφ₁ hφ₂ a ha N N' D hD hN hN' hCan F F'
    hF hF', fun l hl l' hl' => ?_⟩
  have hI := hN.2.2.1
  have hI' := hN'.2.2.1
  have hSet := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_setup_exists φ₁ φ₂ B N N' hI hI' hF hF' hl hl' hN.2.1 hN'.2.1 hCan
  obtain ⟨h1, h2, h3⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_localization_agrees φ₁ φ₂ B hD N N' hI hI' hF hF' hl hl' hSet hkA hN.2.2.2.1 hN'.2.2.2.1 hN.2.1
    hN'.2.1
  obtain ⟨h5, h6, h7⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_ideals_agree φ₁ φ₂ B hD N N' hI hI' hF hF' hl hl' hSet hN.2.2.2.2.1 hN'.2.2.2.2.1 hCan
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_baseChange_flat φ₁ B hD N hI hF hl hCan.2.2.2.2.2.2.2.1,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_baseChange_flat φ₂ B hD N' hI' hF' hl' hCan.2.2.2.2.2.2.2.2⟩
  show N.numGeneratorSets + 1 = N'.numGeneratorSets + 1
  rw [hCan.2.2.2.1]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChildCanonicity
