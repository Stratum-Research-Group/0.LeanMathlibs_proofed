import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
open scoped BigOperators
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (l : ℕ) (v : Fin l → K')
  (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l) (I : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'),
  F₀.p = p → (∀ R ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal F₀.π R) → AlgebraicIndependent K v →
  IntermediateField.adjoin K (Set.range v) = ⊤ → (∀ f : K, algebraMap K K' f ∈ G.pc 0) →
  (∀ i, v i ∈ G.pc (Pi.single i 1)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I → G.IsHomogeneousIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I →
  (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.productBoundaryIdeal F₀.X F₀.π v) I R') →
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I) ∧
  ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I, (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension F₀.X F₀.π R' →
    ∃ (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (E : Finset K'), (∀ χ ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧ G.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧
      R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I ∧
      (∀ R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I, R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ↔
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') c.A ≤ R'' ∧ ∀ χ ∈ E, χ ∈ R'')) ∧
      True

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
