import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationOfTilt
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.BoundaryIdealNormBound
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.untiltIdealNorm_boundaryIdeal_pow_lt_one {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} (hN : 1 ≤ N) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X) : Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
  have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.untiltIdealNorm_nonneg _ _ _
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N < 1 := pow_lt_one₀ h0 hP.2.2.2 (by omega)
  have h2 : ((Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) : NNReal) : ℝ) < 1 := by
    rw [Real.coe_toNNReal _ (pow_nonneg h0 _)]
    exact h1
  exact_mod_cast h2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.BoundaryIdealNormBound
