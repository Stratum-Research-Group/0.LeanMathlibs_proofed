import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransportOfEtaleJacobian
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianUnits.JacobianDeterminant
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogJacobianDeterminants
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNormHom (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : WittVector p O →* ℝ≥0 where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ
  map_one' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.1

section
variable {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.prod_mul_det_logJacobian_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') :
    (∏ i, L.Φ (C.logCoordOrOne i)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det * ∏ l, C'.logCoordOrOne l := by
  have hmat : Matrix.diagonal (fun i => L.Φ (C.logCoordOrOne i)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L * Matrix.diagonal (fun l => C'.logCoordOrOne l) := by
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord C C' L i hi l]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian, Matrix.of_apply]
      ring
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, one_mul]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian, Matrix.of_apply, if_neg hi]
      ring
  have := congrArg Matrix.det hmat
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNorm_det_logJacobianMatrix (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (τ' : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j' τ')
    (hU : IsUnit (Ideal.Quotient.mk (Ideal.span {C'.equation p}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det))
    (hlog : ∀ l ∈ C'.xs, Vp.v (τ' l) < 1 → ∑ i ∈ C.xs, L.a i l = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det) = 1 := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp n S' C' j' τ' hL
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j' (C'.equation p)) hξ
  have hunit : ∀ x, IsUnit x → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) x = 1 := hN.2.2.2.2.2.2.2.2.2.1
  have hle : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) x ≤ 1 := hN.2.2.2.2.2.1
  set N := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNormHom Vp (j' (C'.equation p)) hξ with hNdef
  have hNapp : ∀ x, N x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) x := fun x => rfl
  have hM : N (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det) = 1 := by
    obtain ⟨u, hu⟩ := hU
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : S' ⧸ Ideal.span {C'.equation p})
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det * y - 1 ∈ Ideal.span {C'.equation p} := by
      rw [← Ideal.Quotient.eq, map_mul, hy, ← hu, Units.mul_inv, map_one]
    have h2 : j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det * j' y - 1 ∈ Ideal.span {j' (C'.equation p)} := by
      have := Ideal.mem_map_of_mem j' h1
      rwa [Ideal.map_span, Set.image_singleton, map_sub, map_mul, map_one] at this
    have h3 : N (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det) * N (j' y) = 1 := by
      rw [← map_mul, hNapp, hN.2.2.2.2.2.2.1 _ _ h2, hunit 1 isUnit_one]
    have h4 : N (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det) ≤ 1 := hle _
    have h5 : N (j' y) ≤ 1 := hle _
    by_contra hne
    have hlt : N (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det) < 1 := lt_of_le_of_ne h4 hne
    have : N (j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L).det) * N (j' y) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h5) hlt
    rw [h3] at this; exact lt_irrefl _ this
  set Nl : Fin n → ℝ≥0 := fun l => N (j' (C'.logCoordOrOne l)) with hNl
  have hnu : ∀ l ∈ C'.xs, Nl l = Vp.v (τ' l) := by
    intro l hl
    obtain ⟨w, hw, h⟩ := hL.1 l hl
    simp only [hNl, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hl, h, map_mul]
    rw [hNapp, hNapp, hN.1, hunit w hw, mul_one]
  have hnu0 : ∀ l ∉ C'.xs, Nl l = 1 := by
    intro l hl
    simp only [hNl, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_neg hl, map_one]
  have hphi : ∀ i, N (j' (L.Φ (C.logCoordOrOne i))) = if i ∈ C.xs then ∏ l, Nl l ^ L.a i l else 1 := by
    intro i
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [if_pos hi, hν, L.hx i hi, map_mul, map_mul, map_prod, map_prod, hNapp (j' (L.u i)),
        hunit _ ((L.u_unit i).map j'), mul_one]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_pow, map_pow]
      by_cases hl : l ∈ C'.xs
      · have hν' : C'.logCoordOrOne l = C'.coord l := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hl]
        simp only [hNl, hν']
      · rw [L.a_zero i l hl, pow_zero, pow_zero]
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [if_neg hi, hν, map_one, map_one, map_one]
  have hexp : ∀ l, Nl l ^ (∑ i ∈ C.xs, L.a i l) = Nl l := by
    intro l
    by_cases hl : l ∈ C'.xs
    · rcases lt_or_eq_of_le (show Vp.v (τ' l) ≤ 1 from Vp.le_one _) with h | h
      · rw [hlog l hl h, pow_one]
      · rw [hnu l hl, h, one_pow]
    · rw [hnu0 l hl, one_pow]
  have hprodphi : N (j' (∏ i, L.Φ (C.logCoordOrOne i))) = ∏ l, Nl l := by
    rw [map_prod, map_prod, Finset.prod_congr rfl (fun i _ => hphi i), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, hexp l]
  have hprodnu : N (j' (∏ l, C'.logCoordOrOne l)) = ∏ l, Nl l := by
    rw [map_prod, map_prod]
  have hne : (∏ l, Nl l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    by_cases hl : l ∈ C'.xs
    · rw [hnu l hl]
      intro h0
      have hτ : τ' l = 0 := Vp.eq_zero _ h0
      apply hL.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hτ]; exact zero_pow (by have := C'.α_pos l hl; omega))
    · rw [hnu0 l hl]; exact one_ne_zero
  have key := congrArg (fun x => N (j' x)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.prod_mul_det_logJacobian_eq C C' L)
  simp only [map_mul] at key
  rw [hprodphi, hprodnu, hM, one_mul] at key
  rw [← hNapp]
  have := mul_left_cancel₀ hne (key.trans (mul_one _).symm)
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNorm_jacobianDet_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (hn : n = n')
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j' : S' →+* WittVector p O) (τ' : Fin n' → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j' τ')
    (hU : IsUnit (Ideal.Quotient.mk (Ideal.span {C'.equation p})
      (Matrix.det (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i (Fin.cast hn k)))))
    (hlog : ∀ l ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) (j' (C'.coord l)) < 1 → ∑ i ∈ C.xs, L.a i l = 1)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (E : Fin n → MvPowerSeries (Fin n') (WittVector p O))
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J')
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i)))
      + algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet hn E) = 1 := by
  subst hn
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet rfl E = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet]
  have em : (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i (Fin.cast rfl k)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L := by
    ext i k; simp
  rw [em] at hU
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianUnits.jacobianDet_eq Vp C C' L j' τ' J' E hL hJ hE]
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp n S' C' j' τ' hL
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j' (C'.equation p)) hξ
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNorm_det_logJacobianMatrix Vp C C' L j' τ' hL hU fun l hl hv => hlog l hl ?_
  obtain ⟨w, hw, h⟩ := hL.1 l hl
  rw [h, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  exact hv

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.etale_jacobian_of_dim_jacobian_log (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ChartDimensionsEqual.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianUnitModEquation.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogMultiplicitiesSumOne.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.EtaleJacobianUnitNorm.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ L γ h χ' L' γ' h' Φ φq φb hq hb hc hsm hcol
  have hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.IsEtaleOverDatum X χ L χ' L' Φ φq φb := ⟨hq, hb, hc, hsm, hcol⟩
  have hn := hD s X χ L γ h χ' L' γ' h' Φ φq φb hO
  refine ⟨hn, fun j' cj' J' E hJ' _hE0 hE => ?_⟩
  obtain ⟨τ', hl'⟩ := cj'.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.untiltNorm_jacobianDet_eq_one Vp hn χ.C χ'.C Φ j' τ' hl' (hU s X χ L γ h χ' L' γ' h' Φ φq φb hO hn)
    (hM s X O Vp hAC hSF χ L γ h χ' L' γ' h' Φ φq φb hO j' cj') J' E hJ' hE

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_transport_of_dim_jacobian_log (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ChartDimensionsEqual.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianUnitModEquation.{u} p)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogMultiplicitiesSumOne.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_transport_of_etale_jacobian p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.etale_jacobian_of_dim_jacobian_log hD hU hM)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogJacobianDeterminants
