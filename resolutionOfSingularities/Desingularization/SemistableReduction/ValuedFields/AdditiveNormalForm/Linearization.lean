import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdditiveGroupAction
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

noncomputable def residueMap (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  (if l = l₀ then 0 else X l) + C (x l) * X l₀ ^ p ^ (d l₀ - d l)

noncomputable def residueCharacter (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  if l = l₀ then C (x l₀)⁻¹ * X l₀ else
    X l - C (x l * (x l₀)⁻¹ ^ p ^ (d l₀ - d l)) * X l₀ ^ p ^ (d l₀ - d l)

variable {p}

lemma isAdditive_linearize (d : Fin s → ℕ) (x : Fin s → κ) (l₀ i : Fin s) : IsAdditive (residueCharacter p d x l₀ i) := by
  unfold residueCharacter
  split_ifs
  · exact isAdditive_C_mul (isAdditive_X _) _
  · exact isAdditive_sub (isAdditive_X _) (isAdditive_C_mul (isAdditive_X_pow (p := p) _ _) _)

lemma delinearize_linearize (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (residueMap p d x l₀) (residueCharacter p d x l₀ i) = X i := by
  have hinv : ∀ q : ℕ, (C (x l₀)⁻¹ : MvPolynomial (Fin s) κ) ^ q * C (x l₀) ^ q = 1 := by
    intro q; rw [← mul_pow, ← C_mul, inv_mul_cancel₀ h0, C_1, one_pow]
  have hl₀ : residueMap p d x l₀ l₀ = C (x l₀) * X l₀ := by simp [residueMap]
  unfold residueCharacter
  split_ifs with hi
  · subst hi
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, hl₀]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
  · simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hl₀, C_mul, C_pow]
    simp only [residueMap, if_neg hi, zero_add]
    linear_combination (-(C (x i) * X l₀ ^ p ^ (d l₀ - d i))) * hinv (p ^ (d l₀ - d i))

lemma linearize_delinearize (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (residueCharacter p d x l₀) (residueMap p d x l₀ i) = X i := by
  have hc : residueCharacter p d x l₀ l₀ = C (x l₀)⁻¹ * X l₀ := by simp [residueCharacter]
  unfold residueMap
  split_ifs with hi
  · subst hi
    simp only [map_add, map_zero, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc,
      Nat.sub_self, pow_zero, pow_one, zero_add]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul]
  · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc]
    simp only [residueCharacter, if_neg hi, C_mul, C_pow]
    ring

variable (p) in
noncomputable def shift (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) (k : ℕ) : κ :=
  ∑ l, if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0

noncomputable def polynomial (p : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s)
    (t : MvPolynomial (Fin s) κ) : MvPolynomial (Fin s) κ :=
  ∑ i ∈ Finset.range (d l + 1), C (α l i) * t ^ p ^ i

lemma reduction_eq_truncation (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (y : Fin s → MvPolynomial (Fin s) κ) :
    addOne p d α y = ∑ l, polynomial p d α l (y l) := by
  simp [addOne, polynomial, algebraMap_eq]

lemma truncation_add (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (a b : MvPolynomial (Fin s) κ) :
    polynomial p d α l (a + b) = polynomial p d α l a + polynomial p d α l b := by
  simp only [polynomial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow, mul_add]

lemma truncation_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) : polynomial p d α l 0 = 0 := by
  simp [polynomial, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

lemma sum_shift {M : Type*} [AddCommMonoid M] (e n : ℕ) (f g : ℕ → M) (hg0 : ∀ k < e, g k = 0)
    (hg : ∀ i, g (e + i) = f i) :
    ∑ i ∈ Finset.range n, f i = ∑ k ∈ Finset.range (e + n), g k := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => hg0 k (Finset.mem_range.1 hk)), zero_add]
  exact Finset.sum_congr rfl fun i _ => (hg i).symm

lemma truncation_mono (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ l : Fin s)
    (hmax : x l ≠ 0 → d l ≤ d l₀) :
    polynomial p d α l (C (x l) * X l₀ ^ p ^ (d l₀ - d l)) = ∑ k ∈ Finset.range (d l₀ + 1),
      C (if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0) *
        X l₀ ^ p ^ k := by
  have hq : ∀ i, p ^ i ≠ 0 := fun i => pow_ne_zero _ hp.out.ne_zero
  by_cases hx : x l = 0
  · rw [hx]
    simp only [polynomial, map_zero, zero_mul, zero_pow (hq _), mul_zero, ite_self, Finset.sum_const_zero]
  · have hle := hmax hx
    have he : d l₀ + 1 = (d l₀ - d l) + (d l + 1) := by omega
    rw [he, polynomial]
    apply sum_shift
    · intro k hk; rw [if_neg (by omega), C_0, zero_mul]
    · intro i
      rw [if_pos (by omega), Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_add, C_mul, C_pow]
      ring

lemma natDegree_reduction_eq (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    shift p d α x l₀ (d l₀) = 0 := by
  rw [← hiso, shift]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (Nat.sub_le _ _)]
  by_cases hx : x l = 0
  · simp [hx, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  · rw [Nat.sub_sub_self (hmax l hx)]

lemma sum_eq_add_sum {M : Type*} [AddCommMonoid M] (l₀ : Fin s) (f : Fin s → M) :
    ∑ l, f l = (∑ l, if l = l₀ then 0 else f l) + f l₀ := by
  have : ∀ l, f l = (if l = l₀ then 0 else f l) + (if l = l₀ then f l₀ else 0) := by
    intro l; split_ifs with h <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl fun l _ => this l]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, if_pos (Finset.mem_univ _)]

noncomputable def degreeTwoPart (d : Fin s → ℕ) (l₀ : Fin s) : Fin s → ℕ := fun l => if l = l₀ then d l₀ - 1 else d l

variable (p) in
noncomputable def secondCoefficient (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) :
    Fin s → ℕ → κ := fun l => if l = l₀ then shift p d α x l₀ else α l

lemma reduction_eq (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    addOne p d α (residueMap p d x l₀) = addOne p (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) X := by
  rw [reduction_eq_truncation, reduction_eq_truncation]
  simp only [residueMap, truncation_add]
  rw [Finset.sum_add_distrib, sum_eq_add_sum l₀ (fun l => polynomial p (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) l (X l))]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact truncation_zero _ _ _
    · simp [polynomial, degreeTwoPart, secondCoefficient, h]
  · rw [Finset.sum_congr rfl fun l _ => truncation_mono d α x l₀ l (hmax l), Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    have hb := natDegree_reduction_eq d α x l₀ hmax hiso
    simp only [polynomial, degreeTwoPart, secondCoefficient, if_true]
    change ∑ k ∈ Finset.range (d l₀ + 1), C (shift p d α x l₀ k) * X l₀ ^ p ^ k = _
    rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
    · rw [h0]
    · rw [Finset.sum_range_succ, show d l₀ - 1 + 1 = d l₀ by omega, hb, C_0, zero_mul, add_zero]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm
