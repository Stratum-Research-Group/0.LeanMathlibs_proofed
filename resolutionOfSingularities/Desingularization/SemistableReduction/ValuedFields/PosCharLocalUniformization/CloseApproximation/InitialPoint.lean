import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation

theorem pow_div_eq {F : Type*} [Field F] {D ϖ x g Q : F} {N e : ℕ} (hϖ : ϖ ≠ 0) (hx : x ≠ 0) (hQ : Q ≠ 0)
    (hg : ϖ ^ N / (x * Q) = ϖ * g) :
    D ^ (N + e) / x = ϖ * ((D / ϖ) ^ (N + e) * ϖ ^ e * g * Q) := by
  have h1 : ϖ ^ N = ϖ * g * (x * Q) := (div_eq_iff (mul_ne_zero hx hQ)).1 hg
  have h2 : D ^ (N + e) = (D / ϖ) ^ (N + e) * ϖ ^ e * ϖ ^ N := by
    rw [div_pow, mul_assoc, ← pow_add, add_comm e N]
    field_simp
  rw [h2, h1, div_eq_iff hx]
  ring

theorem initialPoint_close {F : Type*} [Field F] {ι : Type*} [Fintype ι] {x u : ι → F} {x0 π : F}
    (hu : ∀ i, u i ≠ 0) (hx : ∀ i, x i ≠ 0) (h : x0 * ∏ i, x i = π) :
    π / ∏ i, (x i * u i) = x0 * ∏ i, (u i)⁻¹ := by
  have hX : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  have hU : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu i
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← h, div_eq_iff (mul_ne_zero hX hU)]
  field_simp

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation
