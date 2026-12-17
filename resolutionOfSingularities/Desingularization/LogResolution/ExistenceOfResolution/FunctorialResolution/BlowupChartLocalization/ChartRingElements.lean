import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.ReesGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingElements
open Polynomial

universe u

section

variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.localization_mk_eq_zero_iff {A : Type u} [CommRing A] {M : Submonoid A} (x : A) (s : M) :
    Localization.mk x s = (0 : Localization M) ↔ ∃ c : M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.val_chartRingHom (J : Ideal R) (a : J) (r : R) :
    HomogeneousLocalization.val (_root_.Desingularization.Blowup.chartRingHom J a r) =
      Localization.mk ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv J r : reesAlgebra J)) (1 : Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator J a)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.reesGenerator_pow_coe (J : Ideal R) (a : J) (m : ℕ) :
    (((_root_.Desingularization.Blowup.reesGenerator J a ^ m : reesAlgebra J)) : R[X]) = monomial m ((a : R) ^ m) := by
  rw [SubmonoidClass.coe_pow, _root_.Desingularization.Blowup.reesGenerator_coe, monomial_pow, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.exists_pow_mul_eq_zero_of_chart_eq_zero (J : Ideal R) (a : J) (r : R) (h : _root_.Desingularization.Blowup.chartRingHom J a r = 0) :
    ∃ N : ℕ, (a : R) ^ N * r = 0 := by
  have h' := congrArg HomogeneousLocalization.val h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.val_chartRingHom, HomogeneousLocalization.val_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.localization_mk_eq_zero_iff] at h'
  obtain ⟨⟨_, m, rfl⟩, hc⟩ := h'
  refine ⟨m, ?_⟩
  have h1 := congrArg (fun p : reesAlgebra J => ((p : R[X])).coeff m) hc
  simp only [Subalgebra.coe_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.reesGenerator_pow_coe, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, ZeroMemClass.coe_zero,
    coeff_zero] at h1
  rwa [coeff_mul_C, Polynomial.coeff_monomial_apply, if_pos rfl] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.exists_pow_mul_eq_chart (J : Ideal R) (a : J) (h : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J a)) :
    ∃ (n : ℕ) (r : R), r ∈ J ^ n ∧ _root_.Desingularization.Blowup.chartRingHom J a (a : R) ^ n * h = _root_.Desingularization.Blowup.chartRingHom J a r := by
  obtain ⟨m, hm⟩ : ∃ m, _root_.Desingularization.Blowup.reesGenerator J a ^ m = h.den := h.den_mem
  have hnum := h.num_mem_deg
  have hden := h.den_mem_deg
  rw [_root_.Desingularization.Blowup.mem_reesGrading_iff_coeff] at hnum hden
  refine ⟨m, (h.num : R[X]).coeff m, (mem_reesAlgebra_iff J _).1 h.num.2 m, ?_⟩
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.val_chartRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.val_chartRingHom, HomogeneousLocalization.eq_num_div_den h, Localization.mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp only [OneMemClass.coe_one, one_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
    ← hm, _root_.Desingularization.Blowup.reesGenerator_coe, one_pow]
  rw [monomial_pow, one_mul]
  ext i
  rw [← C_pow, coeff_C_mul, coeff_mul_C, Polynomial.coeff_monomial_apply]
  by_cases him : m = i
  · subst him
    simp
  · rw [if_neg him, zero_mul]
    by_cases hd : HomogeneousLocalization.deg h = m
    · rw [hnum i (by omega), mul_zero]
    · have h0 := hden m (Ne.symm hd)
      rw [← hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.reesGenerator_pow_coe, Polynomial.coeff_monomial_apply, if_pos rfl] at h0
      rw [h0, zero_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingElements
