import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.DirectionGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.IntegralProjection
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

attribute [local instance] Polynomial.algebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_projection (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (D : Fin r) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : IsIntegral R x) (c : ℤ) : IsIntegral R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  set N := p.natDegree
  have hsum : x ^ N + ∑ j : Fin N, ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ^ (j : ℕ) = 0 := by
    have h := hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Finset.sum_range] using h
  set a : Fin N → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := fun j => ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) with ha
  have haR : ∀ j, a j ∈ R := fun j => (p.coeff j).2
  set Φ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection (K := K) D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →ₐ[K] LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) with hΦ
  have hΦsum : Φ x ^ N + ∑ j : Fin N, Φ (a j) * Φ x ^ (j : ℕ) = 0 := by
    have h := congrArg Φ hsum
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using h
  let nf : LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → ℕ := fun f => Classical.choose (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_polynomial_shift f)
  have hnf : ∀ f m, nf f ≤ m → ∃ g : Polynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Polynomial.toLaurent g = f * LaurentPolynomial.T m :=
    fun f => Classical.choose_spec (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_polynomial_shift f)
  set M : ℕ := nf (Φ x) + ∑ j : Fin N, nf (Φ (a j)) + (-c).toNat with hM
  have hMx : nf (Φ x) ≤ M := by omega
  have hMa : ∀ j, nf (Φ (a j)) ≤ M := by
    intro j
    have := Finset.single_le_sum (f := fun j => nf (Φ (a j))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hMc : 0 ≤ c + M := by omega
  obtain ⟨F, hF⟩ := hnf _ _ hMx
  choose G' hG' using fun j => hnf _ _ (hMa j)
  set G : Fin N → Polynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := fun j => G' j * Polynomial.X ^ ((N - 1 - j) * M) with hG
  have hGl : ∀ j : Fin N, Polynomial.toLaurent (G j) = Φ (a j) * LaurentPolynomial.T (((N - j : ℕ) * M : ℕ) : ℤ) := by
    intro j
    rw [hG, map_mul, hG' j, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_assoc,
      ← LaurentPolynomial.T_add]
    congr 2
    have hj := j.2
    have e : (N - j : ℕ) * M = M + (N - 1 - j) * M := by
      rw [show N - (j : ℕ) = (N - 1 - j) + 1 by omega, add_mul, one_mul, add_comm]
    rw [e]; push_cast; ring
  have hrel : F ^ N + ∑ j : Fin N, G j * F ^ (j : ℕ) = 0 := by
    apply Polynomial.toLaurent_injective
    rw [map_zero, map_add, map_pow, hF, map_sum]
    simp only [map_mul, map_pow, hF, hGl]
    have e1 : (Φ x * LaurentPolynomial.T M) ^ N = Φ x ^ N * LaurentPolynomial.T ((N * M : ℕ) : ℤ) := by
      rw [mul_pow, LaurentPolynomial.T_pow]; push_cast; ring_nf
    have e2 : ∀ j : Fin N, Φ (a j) * LaurentPolynomial.T (((N - j : ℕ) * M : ℕ) : ℤ) *
        (Φ x * LaurentPolynomial.T M) ^ (j : ℕ) =
        Φ (a j) * Φ x ^ (j : ℕ) * LaurentPolynomial.T ((N * M : ℕ) : ℤ) := by
      intro j
      rw [mul_pow, LaurentPolynomial.T_pow]
      have hj := j.2
      have e : ((N * M : ℕ) : ℤ) = (((N - j : ℕ) * M : ℕ) : ℤ) + ((j : ℕ) : ℤ) * (M : ℤ) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ← add_mul, Nat.sub_add_cancel hj.le]
      rw [e, LaurentPolynomial.T_add]; ring
    rw [e1, Finset.sum_congr rfl (fun j _ => e2 j), ← Finset.sum_mul, ← add_mul, hΦsum, zero_mul]
  have hG'c : ∀ j n, (G' j).coeff n ∈ R := by
    intro j n
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_toLaurent_natCast, hG' j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_mul_T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_gradingAlongDirection]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hR D _ (haR j)
  have hGi : ∀ j, IsIntegral (Polynomial R) (G j) := by
    intro j
    refine Polynomial.isIntegral_iff_isIntegral_coeff.2 (fun n => ?_)
    rw [hG, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem (hG'c j _)
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem R.zero_mem
  let C := integralClosure (Polynomial R) (Polynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  let f : Fin N → C := fun j => ⟨G j, (mem_integralClosure_iff _ _).2 (hGi j)⟩
  have hC : IsIntegral C F := by
    refine ⟨Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    exact hrel
  have hFi : IsIntegral (Polynomial R) F := isIntegral_trans F hC
  have h := Polynomial.isIntegral_iff_isIntegral_coeff.1 hFi (c + M).toNat
  have hco : F.coeff (c + M).toNat = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_toLaurent_natCast, hF, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_mul_T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_gradingAlongDirection, Int.toNat_of_nonneg hMc, add_sub_cancel_right]
  rw [hco] at h
  exact h

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.IntegralProjection
