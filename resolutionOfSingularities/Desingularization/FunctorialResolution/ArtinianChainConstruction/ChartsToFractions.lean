import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.TorusInvariantDescent.FractionMap
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartsToFractions
universe u

section

open Polynomial

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions (𝔟 : Submodule A K) (b : K) (hb : IsUnit b) : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b →+* K :=
  (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb).comp (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b).val.toRingHom

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions (𝔟 : Submodule A K) (b : K) (hb : IsUnit b) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) (hg : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb g)) :
    Localization.Away g →+* K :=
  IsLocalization.Away.lift g hg

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra (𝔟 : Submodule A K) (b : K) (hb : IsUnit b) {mc : ℕ} (cc : Fin mc → K) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)
    (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)
    ((fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (y : Localization.Away b)) '' (nn : Set _))
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (g : Localization.Away b))

end

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartsToFractions
