import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBaseSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMovesSupplement
open scoped BigOperators
section
universe u
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveFixesCenterAndMonomials : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'),
    (Y = X'.F.X ∨ ∃ W₁, X'.F.IsBlowupModel W₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace Y W₁ ∧ X'.F.G.IsCoveredByHomogeneousCharts Y ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsEquivariant V N? X' Y) →
    X'.F.IsAdmissibleIdeal Y J →
    ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K'), P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X → R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup Y J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R →
    (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm Y J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm Y J P) →
    ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HasSameGeometricCenter P Q R ∧ ∀ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R, Q.seminorm m = P.seminorm m

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMovesSupplement
