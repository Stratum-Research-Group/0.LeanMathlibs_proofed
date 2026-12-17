import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.BlowupChartAgreement
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealPowers.NormalizedIdealPowers
import Desingularization.FunctorialResolution.ArtinianChainConstruction.RefinedChartLocalization
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.Definitions
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.RegularityFromChains
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.snc_regular_of_chain_snc (hX : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainSncOverCenter.{u}) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPiecesNormalCrossings.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF _hFS hP hYc C hC hV hNn
  have hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := hC.1
  have hunit : ∀ i, IsUnit (C.chartGenerator i) := hC.2.1
  have hN : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS C.chartGenerator C.centerGenerator :=
    ⟨hC.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1⟩
  have hTie : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e C.chartGenerator C.centerGenerator := by
    intro i c c' hc hc' hcm hc'm hu ρ hXX
    have hEq := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedSet_eq_and_ratioSet_eq k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hDim hFF hP
      C.chartCount C.chartGenerator hspan hunit c c' hc hc' hcm hc'm hu ρ hXX
    have hOK := hNn i c c' hc hc' hcm hc'm hu
    rw [hEq.1, hEq.2] at hOK
    exact hOK
  have hXp := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.refinedChartLocalization_of_chartLocalization _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupCharts_locally_agree_and_ideal_principal k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF hP C.chartCount C.chartGenerator hspan hunit C.centerCount C.centerGenerator hN hTie
  exact hX k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP hYc
    C.chartCount C.chartGenerator hspan hunit C.centerCount C.centerGenerator C.jetCount C.jetGenerator hN hXp hC.2.2.2.1 hV

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.RegularityFromChains
