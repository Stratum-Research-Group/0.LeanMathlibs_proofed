import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.WeierstrassFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.BallPointScaling
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_mem_of_coeff_mem {R : Type*} [CommRing R] (J : Ideal R) (ψ : PowerSeries R →ₐ[R] R)
    (G : PowerSeries R) (hG : ∀ i, PowerSeries.coeff i G ∈ J) (M : ℕ) (hM : ψ PowerSeries.X ^ M ∈ J) :
    ψ G ∈ J := by
  have hdvd : PowerSeries.X ^ M ∣ G - (PowerSeries.trunc M G : PowerSeries R) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
  obtain ⟨Rs, hRs⟩ := hdvd
  have hG' : G = (PowerSeries.trunc M G : PowerSeries R) + PowerSeries.X ^ M * Rs := by
    rw [← hRs]; ring
  rw [hG', map_add, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_polynomial_coe]
  refine J.add_mem ?_ (J.mul_mem_right _ hM)
  rw [Polynomial.aeval_eq_sum_range]
  refine J.sum_mem fun i _ => ?_
  rw [smul_eq_mul]
  refine J.mul_mem_right _ ?_
  rw [PowerSeries.coeff_trunc]
  split_ifs
  · exact hG i
  · exact J.zero_mem

end

section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_eq_constantCoeff {R : Type*} [CommRing R] (ψ : PowerSeries R →ₐ[R] R)
    (hX : ψ PowerSeries.X = 0) (G : PowerSeries R) : ψ G = PowerSeries.constantCoeff G := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
  rw [map_add, map_mul, hX, zero_mul, zero_add]
  simpa using ψ.commutes (PowerSeries.constantCoeff G)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isBallPoint_comp_scale (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ρ τ : O) (hτ : V.v τ < 1)
    (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun _ => τ) ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun _ => ρ * τ) (ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ)) := by
  refine ⟨fun _ => ?_, fun i => ?_⟩
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one ρ)) hτ
  · rw [AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_X, map_mul, AlgHom.commutes,
      hψ.2 i, Algebra.algebraMap_self, RingHom.id_apply, map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.comp_univariateEquiv_symm_X (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : O)
    (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun _ => τ) ψ) :
    (ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm.toAlgHom) PowerSeries.X = WittVector.teichmuller p τ := by
  rw [AlgHom.comp_apply]
  change ψ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm PowerSeries.X) = WittVector.teichmuller p τ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv_symm_X, hψ.2 0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.norm_eq_of_decomposition (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (π₀ ρ a : O) (hπ : V.v π₀ < 1)
    (h g g' k : MvPowerSeries (Fin 1) (WittVector p O))
    (hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ g = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g' +
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * k)
    (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) ((ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ)) g) =
      V.v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g') := by
  set χ := ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ) with hχ
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ χ
  obtain ⟨htm, hmul, -, -, -, -, hcong, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have e1 : χ g = WittVector.teichmuller p a * ψ g' + χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * ψ k := by
    simp only [χ, AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, hdec, map_add, map_mul,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcong (χ g) (WittVector.teichmuller p a * ψ g') ?_, hmul, htm]
  rw [e1, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.BallPointScaling
