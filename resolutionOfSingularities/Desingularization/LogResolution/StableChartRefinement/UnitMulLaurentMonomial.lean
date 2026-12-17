import Desingularization.LogResolution.StableChartRefinement.BallConclusion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_norm_sub_lt_norm {y y' : Ω} (h : ‖y' - y‖ < ‖y‖) : y ≠ 0 :=
  norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) h)

theorem norm_mul_sub_mul_lt_norm_mul {y y' z z' : Ω} (hy : ‖y' - y‖ < ‖y‖) (hz : ‖z' - z‖ < ‖z‖) :
    ‖y' * z' - y * z‖ < ‖y * z‖ := by
  have e : y' * z' - y * z = y' * (z' - z) + (y' - y) * z := by ring
  have hy' : ‖y'‖ = ‖y‖ := norm_eq_of_norm_sub_lt hy
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) hy
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg _) hz
  rw [e, norm_mul y z]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hy']
    exact mul_lt_mul_of_pos_left hz hy0
  · rw [norm_mul]
    exact mul_lt_mul_of_pos_right hy hz0

theorem norm_pow_sub_pow_lt_norm_pow {y y' : Ω} (hy : ‖y' - y‖ < ‖y‖) (n : ℕ) : ‖y' ^ n - y ^ n‖ < ‖y ^ n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_lt_norm_mul ih hy

theorem norm_prod_sub_prod_lt_norm_prod {ι : Type} (s : Finset ι) (f f' : ι → Ω) (h : ∀ i ∈ s, ‖f' i - f i‖ < ‖f i‖) :
    ‖∏ i ∈ s, f' i - ∏ i ∈ s, f i‖ < ‖∏ i ∈ s, f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact norm_mul_sub_mul_lt_norm_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_sub_lt_norm_of_mul_eq_of_close {N N' P P' X X' : Ω} (hN : ‖N' - N‖ < ‖N‖) (hP : ‖P' - P‖ < ‖P‖) (h : X * N = P)
    (h' : X' * N' = P') : ‖X' - X‖ < ‖X‖ := by
  have hN0 : N ≠ 0 := ne_zero_of_norm_sub_lt_norm hN
  have hN'n : ‖N'‖ = ‖N‖ := norm_eq_of_norm_sub_lt hN
  have hN'0 : N' ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hN'n
    exact hN0 (norm_eq_zero.1 hN'n.symm)
  have hNp : 0 < ‖N‖ := norm_pos_iff.2 hN0
  have hPp : 0 < ‖P‖ := lt_of_le_of_lt (norm_nonneg _) hP
  have hX : X = P / N := by rw [← h, mul_div_cancel_right₀ _ hN0]
  have hX' : X' = P' / N' := by rw [← h', mul_div_cancel_right₀ _ hN'0]
  have e : X' - X = ((P' - P) * N - P * (N' - N)) / (N' * N) := by
    rw [hX, hX']
    field_simp
    ring
  have hnum : ‖(P' - P) * N - P * (N' - N)‖ < ‖P‖ * ‖N‖ := by
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_right hP hNp
    · rw [norm_neg, norm_mul]
      exact mul_lt_mul_of_pos_left hN hPp
  rw [e, norm_div, norm_mul, hN'n, hX, norm_div]
  calc ‖(P' - P) * N - P * (N' - N)‖ / (‖N‖ * ‖N‖) < ‖P‖ * ‖N‖ / (‖N‖ * ‖N‖) :=
        div_lt_div_of_pos_right hnum (mul_pos hNp hNp)
    _ = ‖P‖ / ‖N‖ := by field_simp

def IsUnitMulLaurentMonomial (R : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (ψ : Ω) : Prop :=
  ∃ e ∈ R, ‖e‖ = 1 ∧ ∃ c : Fin r → ℤ, ψ = e * ∏ i, x i ^ c i

theorem isMonomial_iff_isUnitMulLaurentMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (ψ : Ω) :
    C.IsMonomial ψ ↔ IsUnitMulLaurentMonomial C.R C.x ψ := by
  constructor
  · rintro ⟨e, he, h1, c, rfl⟩
    exact ⟨e, he, congrArg NNReal.toReal h1, c, rfl⟩
  · rintro ⟨e, he, h1, c, rfl⟩
    exact ⟨e, he, NNReal.eq (by simpa using h1), c, rfl⟩

theorem IsUnitMulLaurentMonomial.of_le {R R' : Subalgebra k Ω} (h : R ≤ R') {r : ℕ} {x : Fin r → Ω} {ψ : Ω}
    (hψ : IsUnitMulLaurentMonomial R x ψ) : IsUnitMulLaurentMonomial R' x ψ := by
  obtain ⟨e, he, h1, c, rfl⟩ := hψ
  exact ⟨e, h he, h1, c, rfl⟩

theorem isUnitMulLaurentMonomial_comp_finCast_iff (R : Subalgebra k Ω) {r r' : ℕ} (hr : r = r') (x : Fin r' → Ω) (ψ : Ω) :
    IsUnitMulLaurentMonomial R (fun i => x (Fin.cast hr i)) ψ ↔ IsUnitMulLaurentMonomial R x ψ := by
  subst hr
  simp

theorem isUnitMulLaurentMonomial_of_norm_eq_one {R : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) {h : Ω} (hR : h ∈ R)
    (h1 : ‖h‖ = 1) : IsUnitMulLaurentMonomial R x h :=
  ⟨h, hR, h1, 0, by simp⟩

theorem IsUnitMulLaurentMonomial.mul {R : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} (hx0 : ∀ i, x i ≠ 0) {ψ φ : Ω}
    (hψ : IsUnitMulLaurentMonomial R x ψ) (hφ : IsUnitMulLaurentMonomial R x φ) : IsUnitMulLaurentMonomial R x (ψ * φ) := by
  obtain ⟨e, he, h1, c, rfl⟩ := hψ
  obtain ⟨e', he', h1', c', rfl⟩ := hφ
  refine ⟨e * e', R.mul_mem he he', by rw [norm_mul, h1, h1', one_mul], c + c', ?_⟩
  have : ∏ i, x i ^ (c + c') i = (∏ i, x i ^ c i) * ∏ i, x i ^ c' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx0 i) _ _
  rw [this]
  ring

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
