import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminormSupplement
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

variable (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
include hCy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_map_presentation_eq_untiltNorm {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K')
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι X j τ) (s : c.S) :
    X.seminorm (ι ((c.σ s : c.A) : K)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ (j s) : ℝ) := by
  obtain ⟨h, e⟩ := hX.2.2 s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_untiltFieldNorm_eval X h, ← e, (hCy X.ξ X.dist).2.2.2.2.2.1, (hCy X.ξ X.dist).1]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminormSupplement
