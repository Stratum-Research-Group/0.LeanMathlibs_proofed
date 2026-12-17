import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.FrobeniusRootCoefficients
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

noncomputable def additivityDefectPow (κ : Type u) [Field κ] (n : ℕ) : MvPolynomial (Fin 2) κ :=
  (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n

noncomputable def additivityDefect (γ : Polynomial κ) : MvPolynomial (Fin 2) κ :=
  Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ - Polynomial.aeval (X 0) γ -
    Polynomial.aeval (X 1) γ

omit [CharP κ p] hp in
lemma isHomogeneous_additivityDefectPow (n : ℕ) : (additivityDefectPow κ n).IsHomogeneous n := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) κ).IsHomogeneous 1 :=
    (isHomogeneous_X κ 0).add (isHomogeneous_X κ 1)
  have h2 := h1.pow n
  have h3 := (isHomogeneous_X κ (0 : Fin 2)).pow n
  have h4 := (isHomogeneous_X κ (1 : Fin 2)).pow n
  simp only [one_mul, mul_one] at h2 h3 h4
  exact (h2.sub h3).sub h4

omit [CharP κ p] hp in
lemma constantCoeff_additivityDefectPow (n : ℕ) (hn : 1 ≤ n) : constantCoeff (additivityDefectPow κ n) = 0 := by
  simp [additivityDefectPow, zero_pow (by omega : n ≠ 0)]

lemma additivityDefectPow_pow_prime_pow (n k : ℕ) : additivityDefectPow κ n ^ p ^ k = additivityDefectPow κ (n * p ^ k) := by
  simp only [additivityDefectPow, sub_pow_char_pow, add_pow_char_pow, pow_mul]

omit [CharP κ p] hp in
lemma additivityDefectPow_eq_map_int (n : ℕ) : additivityDefectPow κ n = map (Int.castRingHom κ)
    ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ n - X 0 ^ n - X 1 ^ n) := by
  simp [additivityDefectPow]

lemma coeff_additivityDefectPow_pow_prime_pow (n k : ℕ) (m : Fin 2 →₀ ℕ) : coeff m (additivityDefectPow κ n) ^ p ^ k = coeff m (additivityDefectPow κ n) := by
  have : ExpChar κ p := ExpChar.prime hp.out
  rw [additivityDefectPow_eq_map_int, coeff_map, ← iterateFrobenius_def, eq_intCast (Int.castRingHom κ), map_intCast]

omit [CharP κ p] hp in
lemma additivityDefect_eq_sum_range (γ : Polynomial κ) (n : ℕ) (hn : γ.natDegree < n) :
    additivityDefect γ = ∑ i ∈ Finset.range n, C (γ.coeff i) * additivityDefectPow κ i := by
  unfold additivityDefect additivityDefectPow
  rw [Polynomial.aeval_eq_sum_range' hn, Polynomial.aeval_eq_sum_range' hn,
    Polynomial.aeval_eq_sum_range' hn]
  simp only [Algebra.smul_def, algebraMap_eq, ← Finset.sum_sub_distrib, mul_sub]

omit [CharP κ p] hp in
lemma coeff_additivityDefect_of_degree_eq (γ : Polynomial κ) (N : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree = N) :
    coeff m (additivityDefect γ) = γ.coeff N * coeff m (additivityDefectPow κ N) := by
  rw [additivityDefect_eq_sum_range γ (max (γ.natDegree + 1) (N + 1)) (by omega), coeff_sum,
    Finset.sum_eq_single N, coeff_C_mul]
  · intro i _ hi
    rw [coeff_C_mul, (isHomogeneous_additivityDefectPow i).coeff_eq_zero (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

omit [CharP κ p] hp in
lemma additivityDefect_add (γ ρ : Polynomial κ) : additivityDefect (γ + ρ) = additivityDefect γ + additivityDefect ρ := by
  simp only [additivityDefect, map_add]; ring

omit [CharP κ p] hp in
lemma additivityDefect_sub (γ ρ : Polynomial κ) : additivityDefect (γ - ρ) = additivityDefect γ - additivityDefect ρ := by
  simp only [additivityDefect, map_sub]; ring

omit [CharP κ p] hp in
lemma additivityDefect_zero : additivityDefect (0 : Polynomial κ) = 0 := by simp [additivityDefect]

omit [CharP κ p] hp in
lemma additivityDefect_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial κ) :
    additivityDefect (∑ i ∈ s, f i) = ∑ i ∈ s, additivityDefect (f i) := by
  simp only [additivityDefect, map_sum, Finset.sum_sub_distrib]

omit [CharP κ p] hp in
lemma additivityDefect_C_mul_X_pow (a : κ) (k : ℕ) :
    additivityDefect (Polynomial.C a * Polynomial.X ^ k) = C a * additivityDefectPow κ k := by
  simp only [additivityDefect, additivityDefectPow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  ring

lemma additivePolyEval_sub {σ : Type} {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (f g : Fin r → MvPolynomial σ κ) : additivePolyEval p d α (f - g) = additivePolyEval p d α f - additivePolyEval p d α g := by
  simp only [additivePolyEval, Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

end Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm
