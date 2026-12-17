import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbeddingProperty
section
universe u
open NNReal

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsUntiltEmbeddingOfValuation : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  (L : Type u) [Field L] [CharZero L], (∃ s : Finset L, IntermediateField.adjoin ℚ (s : Set L) = ⊤) → ∀ v : Valuation L ℝ≥0, v (p : L) < 1 →
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsPointOfSeminorm V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∃ (ξ : WittVector p O) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ ∧ ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (η x) = v x

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbeddingProperty
