import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.UnipotentTowers

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def coordwiseDiv (q : ℕ) {σ : Type} (m : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun a => a / q) (by simp) m

lemma coordwiseDiv_smul (q : ℕ) (hq : 0 < q) {σ : Type} (n : σ →₀ ℕ) : coordwiseDiv q (q • n) = n := by
  ext i; simp [coordwiseDiv, Nat.mul_div_cancel_left _ hq]

lemma smul_coordwiseDiv_of_dvd (q : ℕ) {σ : Type} (m : σ →₀ ℕ) (h : ∀ i, q ∣ m i) : q • coordwiseDiv q m = m := by
  ext i; simp [coordwiseDiv, Nat.mul_div_cancel' (h i)]

open Classical in
noncomputable def frobeniusRootCoeff (p k : ℕ) {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ)
    (m : σ →₀ ℕ) : κ :=
  if ∀ i, p ^ k ∣ m i then coeff (coordwiseDiv (p ^ k) m) g else 0

lemma pow_prime_pow_eq_map_expand {σ : Type} {κ : Type u} [Field κ] [CharP κ p] (g : MvPolynomial σ κ) (k : ℕ) :
    g ^ p ^ k = map (iterateFrobenius κ p k) (expand (p ^ k) g) := by
  have : ExpChar κ p := ExpChar.prime hp.out
  rw [map_iterateFrobenius_expand]

lemma frobeniusRootCoeff_pow {σ : Type} {κ : Type u} [Field κ] [CharP κ p] (g : MvPolynomial σ κ) (k : ℕ)
    (m : σ →₀ ℕ) : frobeniusRootCoeff p k g m ^ p ^ k = coeff m (g ^ p ^ k) := by
  classical
  have hq : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  rw [pow_prime_pow_eq_map_expand, coeff_map, iterateFrobenius_def]
  unfold frobeniusRootCoeff
  split_ifs with h
  · conv_rhs => rw [← smul_coordwiseDiv_of_dvd (p ^ k) m h]
    rw [coeff_expand_smul _ hq]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [coeff_expand_of_not_dvd (p := p ^ k) (φ := g) hi, zero_pow hq]

lemma frobeniusRootCoeff_smul {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ) (k : ℕ) (n : σ →₀ ℕ) :
    frobeniusRootCoeff p k g (p ^ k • n) = coeff n g := by
  unfold frobeniusRootCoeff
  rw [if_pos (fun i => by simp), coordwiseDiv_smul _ (pow_pos hp.out.pos _)]

lemma totalDegree_pos_of_constantCoeff_eq_zero {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ)
    (h0 : constantCoeff g = 0) (hg : g ≠ 0) : 0 < g.totalDegree := by
  rcases Nat.eq_zero_or_pos g.totalDegree with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    exact absurd (by rw [h, ← constantCoeff_eq, h0, C_0]) hg
  · exact h

lemma coeff_pow_prime_pow_eq_zero_of_lt {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ)
    (h0 : constantCoeff g = 0) (i k N : ℕ) (hik : i < k) (hN : p ^ k * g.totalDegree ≤ N)
    (m : σ →₀ ℕ) (hm : N ≤ m.degree) : coeff m (g ^ p ^ i) = 0 := by
  by_cases hg : g = 0
  · rw [hg, zero_pow (pow_ne_zero _ hp.out.ne_zero), MvPolynomial.coeff_zero_apply]
  apply coeff_eq_zero_of_totalDegree_lt
  have h1 := totalDegree_pow g (p ^ i)
  have h2 := totalDegree_pos_of_constantCoeff_eq_zero g h0 hg
  have h3 : p ^ i < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt hik
  have h4 : p ^ i * g.totalDegree < p ^ k * g.totalDegree := Nat.mul_lt_mul_of_pos_right h3 h2
  have : ∑ i ∈ m.support, m i = m.degree := rfl
  omega

lemma coeff_additivePolyEval_of_le_degree {σ : Type} {κ : Type u} [Field κ] [CharP κ p] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (f : Fin r → MvPolynomial σ κ) (h0 : ∀ l, constantCoeff (f l) = 0) (N : ℕ)
    (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N) (m : σ →₀ ℕ) (hm : N ≤ m.degree) :
    coeff m (additivePolyEval p d α f) = ∑ l, α l (d l) * frobeniusRootCoeff p (d l) (f l) m ^ p ^ d l := by
  unfold additivePolyEval
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, algebraMap_eq, coeff_C_mul,
    frobeniusRootCoeff_pow]
  intro i hi
  rw [algebraMap_eq, coeff_C_mul, coeff_pow_prime_pow_eq_zero_of_lt (f l) (h0 l) i (d l) N (Finset.mem_range.1 hi)
    (hN l) m hm, mul_zero]

end Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm
