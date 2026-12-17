import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.PartialDerivations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.DeterminantFormula
section
open MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.jacDet_eq_det_logJacobianMatrix (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n → O)
    (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J')
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation V
  have hc : ∀ i l, coeff (Finsupp.single l 1) (E i) = j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L i l) := by
    intro i l
    have h := congrArg (coeff (Finsupp.single l 1)) (hE i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.coeff_single_one_eq_logCoordOrOne_mul_partialDeriv C' j' J' hJ.1 hJ.2 l] at h
    rw [← MvPowerSeries.c_eq_algebraMap, map_add, coeff_C, coeff_C_mul] at h
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add] at h
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord C C' L i hi l, map_mul] at h
      exact (mul_left_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.lift_map_coord_ne_zero V C C' L j' τ' hL i hi) h).symm
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, map_one, one_mul] at h
      rw [← h]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, hi]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet
  rw [RingHom.map_det]
  congr 1
  ext i l
  simp [hc]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (Φ : S →+* S') : Matrix (Fin n) (Fin n) S' :=
  Matrix.of fun i k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' k (Φ (C.coord i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.det_partialDerivMatrix_mul_prod (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix C C' L.Φ).det * ∏ k, C'.logCoordOrOne k = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det * ∏ i, L.Φ (C.logCoordOrOne i) := by
  have hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix C C' L.Φ * Matrix.diagonal C'.logCoordOrOne =
      Matrix.diagonal (fun i => L.Φ (C.logCoordOrOne i)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L := by
    ext i l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord C C' L i hi l]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix, Matrix.of_apply]
      ring
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, one_mul]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, Matrix.of_apply, if_neg hi]
      ring
  have := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at this
  rw [this, mul_comm]

end

section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logJacobianDeterminantFormula (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsJacobianDifferentialRelation V n S S' := by
  intro C C' L Lb hΦ
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix C C' L.Φ, ?_, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.kaehlerD_eq_sum_partialDeriv C' (L.Φ (C.coord i)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.det_partialDerivMatrix_mul_prod C C' L⟩
  intro C₁ C₁' L₁ h j' τ' J' E hL hJ _hE0 hE
  rcases h with ⟨rfl, rfl, hL₁⟩ | ⟨rfl, rfl, hL₁⟩
  · obtain rfl := eq_of_heq hL₁
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.jacDet_eq_det_logJacobianMatrix V C₁ C₁' L₁ j' τ' J' E hL hJ hE
  · obtain rfl := eq_of_heq hL₁
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation V
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.jacDet_eq_det_logJacobianMatrix V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') L₁ j' τ' J' E hL hJ hE]
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.det_partialDerivMatrix_mul_prod (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') L₁
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.det_partialDerivMatrix_mul_prod C C' L
    have hMe : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') L₁.Φ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivMatrix C C' L.Φ := by rw [hΦ]; rfl
    have hνe : ∏ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').logCoordOrOne k = ∏ k, C'.logCoordOrOne k := rfl
    have hPe : ∏ i, L₁.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne i) = ∏ i, L.Φ (C.logCoordOrOne i) := by rw [hΦ]; rfl
    rw [hMe, hνe, hPe, h2] at h1
    have hP : j' (∏ i, L.Φ (C.logCoordOrOne i)) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : i ∈ C.xs
      · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
        rw [hν, hΦ]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.lift_map_coord_ne_zero V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') L₁ j' τ' hL i hi
      · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
        rw [hν, map_one, map_one]
        exact one_ne_zero
    have h3 := congrArg j' h1
    rw [map_mul, map_mul] at h3
    exact (mul_right_cancel₀ hP h3).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.DeterminantFormula
