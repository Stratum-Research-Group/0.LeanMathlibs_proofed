import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBaseSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivarianceSupplement
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivariantOfStableIdealOverEquivariant : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (W₁ U₁ U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'), X'.F.IsBlowupModel W₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U₁ W₁ → X'.F.G.IsCoveredByHomogeneousCharts U₁ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsEquivariant V N? X' U₁ →
    X'.F.IsAdmissibleIdeal U₁ J → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup U₁ J) → U.Nonempty → X'.F.G.IsCoveredByHomogeneousCharts U →
    (∀ R ∈ U, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsStableOn V N? X' U₁ U J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsEquivariant V N? X' U

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivarianceSupplement
