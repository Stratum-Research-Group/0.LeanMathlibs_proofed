import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebraSupplement
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_one_of_inv_mem_unitBallSubalgebra (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ι : K →ₐ[k] K') {f : K} (hf : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy X ι)
    (hi : f⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy X ι) (h0 : f ≠ 0) : X.seminorm (ι f) = 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy X hf.1 hi.1
  rw [← map_mul, mul_inv_cancel₀ h0, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_one hCy] at this
  have h1 := hf.2
  have h2 := hi.2
  have n1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg X (ι f)
  have n2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg X (ι f⁻¹)
  nlinarith

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebraSupplement
