import Desingularization.SemistableReduction.PolydiscInvariance.ChartDescentDefs
import Desingularization.SemistableReduction.PolydiscInvariance.PowerScalingSpecialization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DenominatorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem inv_pow_mul_pow_mul_mem {R R₁ : Subalgebra k K} (hRR : R ≤ R₁) {p j x : K} {N m A : ℕ} (hp : p ∈ R)
    (hpj : p ^ N / j ∈ R₁) (hx : x ∈ R) (hle : m * N ≤ A) : (j ^ m)⁻¹ * (p ^ A * x) ∈ R₁ := by
  have e : (j ^ m)⁻¹ * (p ^ A * x) = p ^ (A - m * N) * (p ^ N / j) ^ m * x := by
    conv_lhs => rw [show A = (A - m * N) + N * m by rw [mul_comm N m]; omega]
    rw [pow_add, div_pow, ← pow_mul]
    ring
  rw [e]
  exact R₁.mul_mem (R₁.mul_mem (hRR (R.pow_mem hp _)) (R₁.pow_mem hpj m)) (hRR hx)

theorem hasCoeffsIn_C_inv_pow_mul_scaled {R R₁ : Subalgebra k K} (hRR : R ≤ R₁) (τ : SeriesAlgHom k K σ) (hmove : IsDeformation τ) (hkeep : PreservesCoeffs τ R)
    {p j a : K} {N m M : ℕ} (hp : p ∈ R) (hpj : p ^ N / j ∈ R₁) (ha : a ∈ R) (ha1 : a / j ^ m ∈ R₁)
    (hM : m * N ≤ M) : HasCoeffsIn (R₁ : Set K) (C (j ^ m)⁻¹ * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) a) := by
  intro d
  rw [coeff_C_mul, coeff_rescaleAlgHom_pow]
  by_cases hd : d = 0
  · subst hd
    rw [map_zero, mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hmove a,
      inv_mul_eq_div]
    exact ha1
  · have h2 : 0 < Finsupp.degree d :=
      Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    have h3 : M ≤ M * Finsupp.degree d := Nat.le_mul_of_pos_right M h2
    exact inv_pow_mul_pow_mul_mem hRR hp hpj (hkeep a ha d) (le_trans hM h3)

end Desingularization.SemistableReduction.CubeTranslations.DenominatorBounds
