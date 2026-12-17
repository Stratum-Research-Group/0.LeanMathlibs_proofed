import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentationSupplement
section

open NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime]

end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsGradedFractionOfBaseIn : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N → ∀ (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R ∧ h = a / s ∧
      ∀ l', h ∈ X'.F.G.pc l' → ∃ ls, a ∈ X'.F.G.pc (l' + ls) ∧ s ∈ X'.F.G.pc ls

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentationSupplement
