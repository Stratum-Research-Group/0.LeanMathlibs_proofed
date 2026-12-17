import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.ReesGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ChartRingPowers
open Polynomial

universe u

section

variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.localization_mk_one_pow (S : Submonoid R) (x : R) (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartRingHom_val (I : Ideal R) (a : ↥I) (r : R) :
    (_root_.Desingularization.Blowup.chartRingHom I a r).val =
      Localization.mk ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I r : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator I a))) := by
  rw [_root_.Desingularization.Blowup.chartRingHom_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mul_pow_eq_chartRingHom (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧ z * _root_.Desingularization.Blowup.chartRingHom I a (a : R) ^ n = _root_.Desingularization.Blowup.chartRingHom I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (_root_.Desingularization.Blowup.mem_reesGrading_iff_monomial I z.deg z.num).mp z.num_mem_deg
  have hdencoe : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [_root_.Desingularization.Blowup.reesGenerator_coe, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, hik ▸ hs, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I (a : R) : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I s : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, hdencoe, hik, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartRingHom_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, by simp, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (_root_.Desingularization.Blowup.mem_reesGrading_iff_coeff I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [hdencoe] at h0
      simpa using h0
    have hden0 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [hdencoe, hak]
      simp
    have h0S : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator I a) := ⟨k, hk.trans hden0⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartRingHom_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h0S⟩, by simp [hden0]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_eq_zero_of_chartRingHom_eq_zero (I : Ideal R) (a : ↥I) {y : R} (hy : _root_.Desingularization.Blowup.chartRingHom I a y = 0) :
    ∃ k : ℕ, (a : R) ^ k * y = 0 := by
  have h1 : (_root_.Desingularization.Blowup.chartRingHom I a y).val = 0 := by rw [hy, HomogeneousLocalization.val_zero]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartRingHom_val, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h1
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := h1
  refine ⟨m, ?_⟩
  have h2 := congrArg (fun p : ↥(reesAlgebra I) => (p : R[X]).coeff m) hc
  simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, _root_.Desingularization.Blowup.reesGenerator_coe, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
    monomial_pow, one_mul, ZeroMemClass.coe_zero, coeff_zero] at h2
  rw [← Polynomial.monomial_zero_left, monomial_mul_monomial, add_zero, Polynomial.coeff_monomial_apply,
    if_pos rfl] at h2
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_chartRingHom_eq (I : Ideal R) (a : ↥I) {r : R} {d : ℕ}
    {s : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I a)}
    (h : _root_.Desingularization.Blowup.chartRingHom I a r = _root_.Desingularization.Blowup.chartRingHom I a (a : R) ^ d * s) :
    ∃ N : ℕ, (a : R) ^ N * r ∈ I ^ (N + d) := by
  obtain ⟨n, x, hx, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mul_pow_eq_chartRingHom I a s
  have h1 : _root_.Desingularization.Blowup.chartRingHom I a ((a : R) ^ n * r - (a : R) ^ d * x) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, h, ← e]; ring
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_eq_zero_of_chartRingHom_eq_zero I a h1
  refine ⟨k + n, ?_⟩
  have h2 : (a : R) ^ (k + n) * r = (a : R) ^ (k + d) * x := by
    rw [pow_add, pow_add]; linear_combination hk
  rw [h2, show k + n + d = (k + d) + n by omega, pow_add I]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow a.2 _) hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ChartRingPowers
