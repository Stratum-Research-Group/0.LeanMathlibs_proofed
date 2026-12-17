import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdditiveNormalFormLinearCoeff
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

noncomputable def subgroup (κ : Type u) [Field κ] (n : ℕ) : MvPolynomial (Fin 2) κ :=
  (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n

noncomputable def difference (γ : Polynomial κ) : MvPolynomial (Fin 2) κ :=
  Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ - Polynomial.aeval (X 0) γ -
    Polynomial.aeval (X 1) γ

omit [CharP κ p] hp in
lemma substHom_map_mul (n : ℕ) : (subgroup κ n).IsHomogeneous n := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) κ).IsHomogeneous 1 :=
    (isHomogeneous_X κ 0).add (isHomogeneous_X κ 1)
  have h2 := h1.pow n
  have h3 := (isHomogeneous_X κ (0 : Fin 2)).pow n
  have h4 := (isHomogeneous_X κ (1 : Fin 2)).pow n
  simp only [one_mul, mul_one] at h2 h3 h4
  exact (h2.sub h3).sub h4

omit [CharP κ p] hp in
lemma substHom_C (n : ℕ) (hn : 1 ≤ n) : constantCoeff (subgroup κ n) = 0 := by
  simp [subgroup, zero_pow (by omega : n ≠ 0)]

lemma substHom_pow (n k : ℕ) : subgroup κ n ^ p ^ k = subgroup κ (n * p ^ k) := by
  simp only [subgroup, sub_pow_char_pow, add_pow_char_pow, pow_mul]

omit [CharP κ p] hp in
lemma substHom_map (n : ℕ) : subgroup κ n = map (Int.castRingHom κ)
    ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ n - X 0 ^ n - X 1 ^ n) := by
  simp [subgroup]

lemma substHom_frobenius (n k : ℕ) (m : Fin 2 →₀ ℕ) : coeff m (subgroup κ n) ^ p ^ k = coeff m (subgroup κ n) := by
  have : ExpChar κ p := ExpChar.prime hp.out
  rw [substHom_map, coeff_map, ← iterateFrobenius_def, eq_intCast (Int.castRingHom κ), map_intCast]

omit [CharP κ p] hp in
lemma difference_eq_sum (γ : Polynomial κ) (n : ℕ) (hn : γ.natDegree < n) :
    difference γ = ∑ i ∈ Finset.range n, C (γ.coeff i) * subgroup κ i := by
  unfold difference subgroup
  rw [Polynomial.aeval_eq_sum_range' hn, Polynomial.aeval_eq_sum_range' hn,
    Polynomial.aeval_eq_sum_range' hn]
  simp only [Algebra.smul_def, algebraMap_eq, ← Finset.sum_sub_distrib, mul_sub]

omit [CharP κ p] hp in
lemma coeff_difference (γ : Polynomial κ) (N : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree = N) :
    coeff m (difference γ) = γ.coeff N * coeff m (subgroup κ N) := by
  rw [difference_eq_sum γ (max (γ.natDegree + 1) (N + 1)) (by omega), coeff_sum,
    Finset.sum_eq_single N, coeff_C_mul]
  · intro i _ hi
    rw [coeff_C_mul, (substHom_map_mul i).coeff_eq_zero (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

omit [CharP κ p] hp in
lemma difference_add (γ ρ : Polynomial κ) : difference (γ + ρ) = difference γ + difference ρ := by
  simp only [difference, map_add]
  ring

omit [CharP κ p] hp in
lemma difference_sub (γ ρ : Polynomial κ) : difference (γ - ρ) = difference γ - difference ρ := by
  simp only [difference, map_sub]
  ring

omit [CharP κ p] hp in
lemma difference_zero : difference (0 : Polynomial κ) = 0 := by simp [difference]

omit [CharP κ p] hp in
lemma difference_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial κ) :
    difference (∑ i ∈ s, f i) = ∑ i ∈ s, difference (f i) := by
  simp only [difference, map_sum, Finset.sum_sub_distrib]

omit [CharP κ p] hp in
lemma difference_monomial (a : κ) (k : ℕ) :
    difference (Polynomial.C a * Polynomial.X ^ k) = C a * subgroup κ k := by
  simp only [difference, subgroup, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  ring

lemma reduction_sub {σ : Type} {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (f g : Fin r → MvPolynomial σ κ) : addOne p d α (f - g) = addOne p d α f - addOne p d α g := by
  simp only [addOne, Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm
