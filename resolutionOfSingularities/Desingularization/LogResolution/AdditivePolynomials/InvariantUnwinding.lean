import Desingularization.LogResolution.AdditivePolynomials.AdditivePolynomialFactorization
import Desingularization.LogResolution.AdditivePolynomials.AdditivePolynomialOfPowerSeries
universe u

namespace Desingularization.LogResolution.AnalyticFrames

theorem invariantUnwindingAddSubgroup {p : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.InvariantUnwindingAddSubgroup.{u} p := by
  intro E _ _ _ N G hG
  exact AdditiveSpan.exists_additivePoly_factorization_of_infinite_addSubgroup p G hG

theorem invariantUnwindingFormalCurve {p : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.InvariantUnwindingFormalCurve.{u} p := by
  intro E _ _ _ N ψ hψ hψ0
  exact AdditiveSpan.exists_additivePoly_factorization_of_powerSeries p ψ hψ hψ0

end Desingularization.LogResolution.AnalyticFrames
