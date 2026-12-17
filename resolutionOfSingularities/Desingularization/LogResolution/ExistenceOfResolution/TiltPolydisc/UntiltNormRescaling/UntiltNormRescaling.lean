import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.UntiltNormRescaling
section
open MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.untiltNorm_congr_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have e : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c, ξ'} := fun c => by
    rw [Ideal.span_insert, h, ← Ideal.span_insert]
  simp only [e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.rescaleTeichmuller_X {n : ℕ} (ρ : Fin n → O) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (X i : MvPowerSeries (Fin n) (WittVector p O)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i := by
  ext m
  classical
  rw [← MvPowerSeries.c_eq_algebraMap]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller, coeff_rescale, coeff_X, coeff_C_mul]
  split_ifs with hm
  · subst hm; simp [Finsupp.prod_single_index]
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.one_ne_zero_of_perfectCompleteValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (1 : O) ≠ 0 := fun h1 => by
  have := congrArg V.v h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.UntiltNormRescaling
