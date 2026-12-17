import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominatorsSupplement
section

universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ExistsHomogeneousBaseChart : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R R0 : Subalgebra k K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) →
  R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 →
  ∃ A0' : Subalgebra k K', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A0' ∧ X'.F.G.IsHomogeneous A0' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A0' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X X'.v ∧ R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A0' ∧
    ∀ x ∈ A0', ∀ l', x ∈ X'.F.G.pc l' →
      ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s ∧ x = a / s ∧ ∃ ls, a ∈ X'.F.G.pc (l' + ls) ∧ s ∈ X'.F.G.pc ls

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousMonomialDenominator : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N → ∀ (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R, ∀ l', h ∈ X'.F.G.pc l' →
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R ∧ h = a / s ∧ ∃ ls, a ∈ X'.F.G.pc (l' + ls) ∧ s ∈ X'.F.G.pc ls

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominatorsSupplement
