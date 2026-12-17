import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.PointLiftDistance
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNormSupplement
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.exists_isPointLift_chartDist_mul_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {n n' : ℕ} (hn : n = n') {S S' : Type u} [CommRing S]
    [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j' : S' →+* WittVector p O)
    (τ' : Fin n' → O) (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n') (WittVector p O))
    (hl' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (hE0 : ∀ i, MvPowerSeries.constantCoeff (E i) = 0)
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i)
    (jQ : S →+* WittVector p O) (τQ : Fin n → O) (hlQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jQ τQ)
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j'.comp L.Φ) jQ)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j'.comp L.Φ) jQ < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet hn E) ^ 2) :
    ∃ (jQ' : S' →+* WittVector p O) (τQ' : Fin n' → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' jQ' τQ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' jQ' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j' jQ' * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet hn E) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j'.comp L.Φ) jQ ∧
      Ideal.span {jQ' (C'.equation p)} = Ideal.span {jQ (C.equation p)} ∧
      ∀ s, jQ' (L.Φ s) - jQ s ∈ Ideal.span {jQ (C.equation p)} := by
  subst hn
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet rfl E = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet]
  rw [e] at hd ⊢
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.exists_isLift_isNear_of_chartDistance_lt_sq V hAC C C' L j' τ' J' E hl' hJ' hE0 hE jQ τQ hlQ hSC hd

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNormSupplement
