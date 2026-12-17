import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X →
    ∀ [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞)

end

end Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone
