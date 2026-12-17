import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedChartGluing.DenominatorAlgebra
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio {K : Type u} [CommRing K] (b b₀ : K) : K := b * Ring.inverse b₀

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AdjoinBlowupChartsEqDenominator : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (mc : ℕ) (cc : Fin mc → K) (b b₀ : K),
    b ∈ Submodule.span A (Set.range cc) → b₀ ∈ Submodule.span A (Set.range cc) → IsUnit b → IsUnit b₀ →
    ∀ hd : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀,
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀ : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)) = _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀) hd

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
