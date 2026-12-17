import Foliation.Curves.GlobalStep.BlowupEffectiveCorrection

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem logDeriv_scaledIterate_pow_div_pow (D : Derivation k K K) (l G : K) (m : ℕ) (hm : 0 < m) (hG : G ≠ 0) (f : K) (j : ℕ)
    (hh : scaledIterate D l G m f j ≠ 0) :
    l * D (scaledIterate D l G m f j ^ m / G ^ j) =
      (m : K) * (scaledIterate D l G m f j ^ m / G ^ j) * (scaledIterate D l G m f (j + 1) / scaledIterate D l G m f j) := by
  have := charZero_of_algebra k K
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set h := scaledIterate D l G m f j
  have e1 : scaledIterate D l G m f (j + 1) = l * D h - (j : K) * h * (l * D G / ((m : K) * G)) := rfl
  rw [e1, Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, div_one]
    have hpm : h ^ m = h ^ (m - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpm]; field_simp; ring
  · have hpm : h ^ m = h ^ (m - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have hpj : G ^ j = G ^ (j - 1) * G := by rw [← pow_succ, Nat.sub_add_cancel hj]
    rw [hpm, hpj]; field_simp

theorem orderOfDerivationLE_mono {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {q q' : WithTop ℤ}
    (h : OrderOfDerivationLE μ θ m q) (hq : q ≤ q') : OrderOfDerivationLE μ θ m q' := by
  obtain ⟨f, hf, hle⟩ := h
  exact ⟨f, hf, le_trans hle (add_le_add_right hq _)⟩

theorem orderOfDerivationLE_of_mul_eq {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m m0 : ℕ} (hm0 : 0 < m0) {a0 b : ℤ}
    (h : OrderOfDerivationLE μ θ m0 (a0 : WithTop ℤ)) (hrel : (m0 : ℤ) * b = m * a0) : OrderOfDerivationLE μ θ m (b : WithTop ℤ) := by
  obtain ⟨f, hf, c, d, hc, hd, hle⟩ := orderOfDerivationLE_exists_int_witness hm0 h
  refine orderOfDerivationLE_of_int_witness hf hc hd ?_
  have hm0' : (0 : ℤ) < m0 := by exact_mod_cast hm0
  have hm' : (0 : ℤ) ≤ m := by positivity
  have h2 := mul_le_mul_of_nonneg_left hle hm'
  have h3 : (m0 : ℤ) * (m * d) ≤ m0 * (m * c + b) := by nlinarith
  exact le_of_mul_le_mul_left h3 hm0'

theorem addValuation_le_of_eq_mul {μ : AddValuation K (WithTop ℤ)} {x y d : K} (hd : 0 ≤ μ d) (h : x = d * y) :
    μ y ≤ μ x := by
  rw [h, AddValuation.map_mul]; exact le_add_of_nonneg_left hd

end
end Foliation.Curves.GlobalStep
