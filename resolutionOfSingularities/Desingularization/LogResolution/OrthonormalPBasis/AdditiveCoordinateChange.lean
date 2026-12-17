import Desingularization.LogResolution.OrthonormalPBasis.AnisotropicNormalForm
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

noncomputable def coordinateChange (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  (if l = l₀ then 0 else X l) + C (x l) * X l₀ ^ p ^ (d l₀ - d l)

noncomputable def coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  if l = l₀ then C (x l₀)⁻¹ * X l₀ else
    X l - C (x l * (x l₀)⁻¹ ^ p ^ (d l₀ - d l)) * X l₀ ^ p ^ (d l₀ - d l)

variable {p}

lemma isAdditive_coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ i : Fin s) : IsAdditive (coordinateChangeInv p d x l₀ i) := by
  unfold coordinateChangeInv
  split_ifs
  · exact isAdditive_C_mul (isAdditive_X _) _
  · exact isAdditive_sub (isAdditive_X _) (isAdditive_C_mul (isAdditive_X_pow_prime_pow (p := p) _ _) _)

lemma aeval_coordinateChange_coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (coordinateChange p d x l₀) (coordinateChangeInv p d x l₀ i) = X i := by
  have hinv : ∀ q : ℕ, (C (x l₀)⁻¹ : MvPolynomial (Fin s) κ) ^ q * C (x l₀) ^ q = 1 := by
    intro q; rw [← mul_pow, ← C_mul, inv_mul_cancel₀ h0, C_1, one_pow]
  have hl₀ : coordinateChange p d x l₀ l₀ = C (x l₀) * X l₀ := by simp [coordinateChange]
  unfold coordinateChangeInv
  split_ifs with hi
  · subst hi
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, hl₀]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
  · simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hl₀, C_mul, C_pow]
    simp only [coordinateChange, if_neg hi, zero_add]
    linear_combination (-(C (x i) * X l₀ ^ p ^ (d l₀ - d i))) * hinv (p ^ (d l₀ - d i))

lemma aeval_coordinateChangeInv_coordinateChange (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (coordinateChangeInv p d x l₀) (coordinateChange p d x l₀ i) = X i := by
  have hc : coordinateChangeInv p d x l₀ l₀ = C (x l₀)⁻¹ * X l₀ := by simp [coordinateChangeInv]
  unfold coordinateChange
  split_ifs with hi
  · subst hi
    simp only [map_add, map_zero, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc,
      Nat.sub_self, pow_zero, pow_one, zero_add]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul]
  · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc]
    simp only [coordinateChangeInv, if_neg hi, C_mul, C_pow]
    ring

variable (p) in
noncomputable def pivotCoeff (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) (k : ℕ) : κ :=
  ∑ l, if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0

noncomputable def additiveComponent (p : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s)
    (t : MvPolynomial (Fin s) κ) : MvPolynomial (Fin s) κ :=
  ∑ i ∈ Finset.range (d l + 1), C (α l i) * t ^ p ^ i

lemma evalAdditivePolynomial_eq_sum_additiveComponent (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (y : Fin s → MvPolynomial (Fin s) κ) :
    evalAdditivePolynomial p d α y = ∑ l, additiveComponent p d α l (y l) := by
  simp [evalAdditivePolynomial, additiveComponent, algebraMap_eq]

lemma additiveComponent_add (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (a b : MvPolynomial (Fin s) κ) :
    additiveComponent p d α l (a + b) = additiveComponent p d α l a + additiveComponent p d α l b := by
  simp only [additiveComponent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow, mul_add]

lemma additiveComponent_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) : additiveComponent p d α l 0 = 0 := by
  simp [additiveComponent, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

lemma sum_range_eq_sum_range_add_of_eq_zero {M : Type*} [AddCommMonoid M] (e n : ℕ) (f g : ℕ → M) (hg0 : ∀ k < e, g k = 0)
    (hg : ∀ i, g (e + i) = f i) :
    ∑ i ∈ Finset.range n, f i = ∑ k ∈ Finset.range (e + n), g k := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => hg0 k (Finset.mem_range.1 hk)), zero_add]
  exact Finset.sum_congr rfl fun i _ => (hg i).symm

lemma additiveComponent_C_mul_X_pow (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ l : Fin s)
    (hmax : x l ≠ 0 → d l ≤ d l₀) :
    additiveComponent p d α l (C (x l) * X l₀ ^ p ^ (d l₀ - d l)) = ∑ k ∈ Finset.range (d l₀ + 1),
      C (if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0) *
        X l₀ ^ p ^ k := by
  have hq : ∀ i, p ^ i ≠ 0 := fun i => pow_ne_zero _ hp.out.ne_zero
  by_cases hx : x l = 0
  · rw [hx]
    simp only [additiveComponent, map_zero, zero_mul, zero_pow (hq _), mul_zero, ite_self, Finset.sum_const_zero]
  · have hle := hmax hx
    have he : d l₀ + 1 = (d l₀ - d l) + (d l + 1) := by omega
    rw [he, additiveComponent]
    apply sum_range_eq_sum_range_add_of_eq_zero
    · intro k hk; rw [if_neg (by omega), C_0, zero_mul]
    · intro i
      rw [if_pos (by omega), Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_add, C_mul, C_pow]
      ring

lemma pivotCoeff_eq_zero_of_sum_eq_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    pivotCoeff p d α x l₀ (d l₀) = 0 := by
  rw [← hiso, pivotCoeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (Nat.sub_le _ _)]
  by_cases hx : x l = 0
  · simp [hx, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  · rw [Nat.sub_sub_self (hmax l hx)]

lemma sum_eq_sum_ite_add {M : Type*} [AddCommMonoid M] (l₀ : Fin s) (f : Fin s → M) :
    ∑ l, f l = (∑ l, if l = l₀ then 0 else f l) + f l₀ := by
  have : ∀ l, f l = (if l = l₀ then 0 else f l) + (if l = l₀ then f l₀ else 0) := by
    intro l; split_ifs with h <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl fun l _ => this l]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, if_pos (Finset.mem_univ _)]

noncomputable def reducedDegrees (d : Fin s → ℕ) (l₀ : Fin s) : Fin s → ℕ := fun l => if l = l₀ then d l₀ - 1 else d l

variable (p) in
noncomputable def reducedCoeffs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) :
    Fin s → ℕ → κ := fun l => if l = l₀ then pivotCoeff p d α x l₀ else α l

lemma evalAdditivePolynomial_coordinateChange (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    evalAdditivePolynomial p d α (coordinateChange p d x l₀) = evalAdditivePolynomial p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) X := by
  rw [evalAdditivePolynomial_eq_sum_additiveComponent, evalAdditivePolynomial_eq_sum_additiveComponent]
  simp only [coordinateChange, additiveComponent_add]
  rw [Finset.sum_add_distrib, sum_eq_sum_ite_add l₀ (fun l => additiveComponent p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l (X l))]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact additiveComponent_zero _ _ _
    · simp [additiveComponent, reducedDegrees, reducedCoeffs, h]
  · rw [Finset.sum_congr rfl fun l _ => additiveComponent_C_mul_X_pow d α x l₀ l (hmax l), Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    have hb := pivotCoeff_eq_zero_of_sum_eq_zero d α x l₀ hmax hiso
    simp only [additiveComponent, reducedDegrees, reducedCoeffs, if_true]
    change ∑ k ∈ Finset.range (d l₀ + 1), C (pivotCoeff p d α x l₀ k) * X l₀ ^ p ^ k = _
    rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
    · rw [h0]
    · rw [Finset.sum_range_succ, show d l₀ - 1 + 1 = d l₀ by omega, hb, C_0, zero_mul, add_zero]

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm
