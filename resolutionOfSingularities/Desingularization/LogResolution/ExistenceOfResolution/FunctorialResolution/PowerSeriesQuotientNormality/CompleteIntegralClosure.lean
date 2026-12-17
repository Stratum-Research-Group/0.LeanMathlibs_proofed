import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.GaussNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.PolynomialDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.CompleteIntegralClosure
section

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coe_truncTotal_of_isHomogeneous {X : MvPowerSeries (Fin n) K} {m : ℕ} (hX : X.IsHomogeneous m) :
    ((MvPowerSeries.truncTotal (m + 1) X : MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) = X := by
  ext β
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hβ
  · rfl
  · by_contra hne
    apply hβ
    have h2 : Finsupp.degree β = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hX (Ne.symm hne)
    omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.homogeneousCompletelyIntegrallyClosed_of_rankOneNorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HomogeneousCompletelyIntegrallyClosed K n := by
  intro P Q C e d γ hP hQ hC _ hQ0 hC0 h
  have hPp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coe_truncTotal_of_isHomogeneous hP
  have hQq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coe_truncTotal_of_isHomogeneous hQ
  have hCc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coe_truncTotal_of_isHomogeneous hC
  have hq : MvPowerSeries.truncTotal (d + 1) Q ≠ 0 := fun h0 =>
    hQ0 (by rw [← hQq, h0, MvPolynomial.coe_zero])
  have hc : MvPowerSeries.truncTotal (γ + 1) C ≠ 0 := fun h0 =>
    hC0 (by rw [← hCc, h0, MvPolynomial.coe_zero])
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mvPolynomial_dvd_of_forall_mul_pow_eq V hq hc (p := MvPowerSeries.truncTotal (e + 1) P) (fun k => by
    obtain ⟨W, ρ, hW, hWe⟩ := h k
    refine ⟨MvPowerSeries.truncTotal (ρ + 1) W, ?_⟩
    apply MvPolynomial.coe_injective
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_mul, MvPolynomial.coe_pow, hPp, hQq, hCc,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coe_truncTotal_of_isHomogeneous hW, hWe])
  exact ⟨(t : MvPowerSeries (Fin n) K), by rw [← hPp, ← hQq, ht, MvPolynomial.coe_mul]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.CompleteIntegralClosure
