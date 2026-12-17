import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsAmbientToricChartAwayAt : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'),
  F₀.p = p → (∀ R ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ R' ∈ X'.F.X, (1 : K') ∉ X'.F.π R' →
    ∃ (I : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K'),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace X'.F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v) I) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v) I) ∧
      (∀ χ ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c X'.v χ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧ X'.F.G.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧
      R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v) I ∧
      (∀ R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v) I, R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ↔
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') c.A ≤ R'' ∧ ∀ χ ∈ E, χ ∈ R'')) ∧
      True ∧
      f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous X'.F.G f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' f ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) f) ∧ X'.F.G.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) f) ∧
      R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) f) ⊆ X'.F.X ∧
      ∀ R'' ∈ X'.F.X, R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) f) ↔
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') c.A ≤ R'' ∧ (∀ χ ∈ E, χ ∈ R'') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R'' f)

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartSupplement
