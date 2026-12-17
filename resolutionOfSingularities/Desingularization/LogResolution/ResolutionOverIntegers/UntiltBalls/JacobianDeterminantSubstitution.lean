import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem jacDetSubstEqMul (n : ℕ) : JacDetSubstEqMul (p := p) (O := O) n := by
  intro E Θ _ hΘ
  unfold jacobianDet
  rw [← Matrix.det_mul]
  congr 1
  ext i k
  rw [Matrix.of_apply, Matrix.mul_apply, MonomialSubstitution.coeff_single_one_subst Θ hΘ]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
