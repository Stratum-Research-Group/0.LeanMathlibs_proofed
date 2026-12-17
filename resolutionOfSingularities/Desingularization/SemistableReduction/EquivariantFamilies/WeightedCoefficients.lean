import Desingularization.SemistableReduction.EquivariantFamilies.TranslatedPointRadiusBound
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {r : ℝ}

def weightedCoeff (φ : Polynomial Ω) (r : ℝ) (i : ℕ) : ℝ := ‖φ.coeff i‖ * r ^ i

def IsWeightedCoeffBoundedAbove (φ : Polynomial Ω) (r : ℝ) (a : ℕ) : Prop := (∀ i, weightedCoeff φ r i ≤ 1) ∧ ∀ i, a < i → weightedCoeff φ r i < 1

def IsLargestIndexOfWeightOne (φ : Polynomial Ω) (r : ℝ) (a : ℕ) : Prop := IsWeightedCoeffBoundedAbove φ r a ∧ weightedCoeff φ r a = 1

theorem norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (x : ι → Ω) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ s, ‖x i‖ < B) : ‖∑ i ∈ s, x i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem IsWeightedCoeffBoundedAbove.mono {φ : Polynomial Ω} {a a' : ℕ} (h : IsWeightedCoeffBoundedAbove φ r a) (ha : a ≤ a') : IsWeightedCoeffBoundedAbove φ r a' :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem weightedCoeff_mul_le (hr : 0 < r) {φ ψ : Polynomial Ω} (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, weightedCoeff φ r x.1 * weightedCoeff ψ r x.2 ≤ B) : weightedCoeff (φ * ψ) r n ≤ B := by
  unfold weightedCoeff
  rw [coeff_mul]
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [← le_div_iff₀ hrn]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [le_div_iff₀ hrn, norm_mul, ← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), pow_add]
  have := h x hx
  unfold weightedCoeff at this
  linarith [show ‖φ.coeff x.1‖ * ‖ψ.coeff x.2‖ * (r ^ x.1 * r ^ x.2) =
    ‖φ.coeff x.1‖ * r ^ x.1 * (‖ψ.coeff x.2‖ * r ^ x.2) by ring]

theorem weightedCoeff_mul_lt_one (hr : 0 < r) {φ ψ : Polynomial Ω} (n : ℕ)
    (h : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, weightedCoeff φ r x.1 * weightedCoeff ψ r x.2 < 1) : weightedCoeff (φ * ψ) r n < 1 := by
  unfold weightedCoeff
  rw [coeff_mul]
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [← lt_div_iff₀ hrn]
  refine norm_sum_lt_of_forall_norm_lt _ _ (by positivity) fun x hx => ?_
  rw [lt_div_iff₀ hrn, norm_mul, ← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), pow_add]
  have := h x hx
  unfold weightedCoeff at this
  linarith [show ‖φ.coeff x.1‖ * ‖ψ.coeff x.2‖ * (r ^ x.1 * r ^ x.2) =
    ‖φ.coeff x.1‖ * r ^ x.1 * (‖ψ.coeff x.2‖ * r ^ x.2) by ring]

theorem weightedCoeff_nonneg (hr : 0 ≤ r) (φ : Polynomial Ω) (i : ℕ) : 0 ≤ weightedCoeff φ r i := by
  unfold weightedCoeff; positivity

theorem IsWeightedCoeffBoundedAbove.mul (hr : 0 < r) {φ ψ : Polynomial Ω} {a b : ℕ} (hφ : IsWeightedCoeffBoundedAbove φ r a) (hψ : IsWeightedCoeffBoundedAbove ψ r b) :
    IsWeightedCoeffBoundedAbove (φ * ψ) r (a + b) := by
  refine ⟨fun n => weightedCoeff_mul_le hr n zero_le_one fun x _ =>
      mul_le_one₀ (hφ.1 _) (weightedCoeff_nonneg hr.le _ _) (hψ.1 _), fun n hn => weightedCoeff_mul_lt_one hr n fun x hx => ?_⟩
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h1 : a < x.1
  · exact (mul_le_of_le_one_right (weightedCoeff_nonneg hr.le _ _) (hψ.1 _)).trans_lt (hφ.2 _ h1)
  · have h2 : b < x.2 := by omega
    exact (mul_le_of_le_one_left (weightedCoeff_nonneg hr.le _ _) (hφ.1 _)).trans_lt (hψ.2 _ h2)

theorem IsLargestIndexOfWeightOne.mul (hr : 0 < r) {φ ψ : Polynomial Ω} {a b : ℕ} (hφ : IsLargestIndexOfWeightOne φ r a) (hψ : IsLargestIndexOfWeightOne ψ r b) :
    IsLargestIndexOfWeightOne (φ * ψ) r (a + b) := by
  classical
  refine ⟨hφ.1.mul hr hψ.1, ?_⟩
  unfold weightedCoeff
  rw [coeff_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 (show (a, b).1 + (a, b).2 = a + b from rfl))]
  have hrn : 0 < r ^ (a + b) := pow_pos hr _
  have hCoeffMulNormEq : ‖φ.coeff a * ψ.coeff b‖ * r ^ (a + b) = 1 := by
    rw [norm_mul, pow_add]
    have h1 := hφ.2; have h2 := hψ.2; unfold weightedCoeff at h1 h2
    calc ‖φ.coeff a‖ * ‖ψ.coeff b‖ * (r ^ a * r ^ b) = (‖φ.coeff a‖ * r ^ a) * (‖ψ.coeff b‖ * r ^ b) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b), φ.coeff x.1 * ψ.coeff x.2‖ <
      ‖φ.coeff a * ψ.coeff b‖ := by
    have hB : ‖φ.coeff a * ψ.coeff b‖ = 1 / r ^ (a + b) := by
      rw [eq_div_iff hrn.ne']; exact hCoeffMulNormEq
    rw [hB]
    refine norm_sum_lt_of_forall_norm_lt _ _ (by positivity) fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [lt_div_iff₀ hrn, norm_mul, ← hx', pow_add]
    have key : weightedCoeff φ r x.1 * weightedCoeff ψ r x.2 < 1 := by
      by_cases h1 : a < x.1
      · exact (mul_le_of_le_one_right (weightedCoeff_nonneg hr.le _ _) (hψ.1.1 _)).trans_lt (hφ.1.2 _ h1)
      · have h2 : b < x.2 := by
          by_contra h2
          exact hne (Prod.ext (by omega) (by omega))
        exact (mul_le_of_le_one_left (weightedCoeff_nonneg hr.le _ _) (hφ.1.1 _)).trans_lt (hψ.1.2 _ h2)
    unfold weightedCoeff at key
    linarith [show ‖φ.coeff x.1‖ * ‖ψ.coeff x.2‖ * (r ^ x.1 * r ^ x.2) =
      ‖φ.coeff x.1‖ * r ^ x.1 * (‖ψ.coeff x.2‖ * r ^ x.2) by ring]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne'
  rw [max_eq_left hrest.le] at this
  rw [this, hCoeffMulNormEq]

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {r : ℝ}

theorem IsWeightedCoeffBoundedAbove.add (hr : 0 ≤ r) {φ ψ : Polynomial Ω} {a b : ℕ} (hφ : IsWeightedCoeffBoundedAbove φ r a) (hψ : IsWeightedCoeffBoundedAbove ψ r b) :
    IsWeightedCoeffBoundedAbove (φ + ψ) r (max a b) := by
  have key : ∀ i, weightedCoeff (φ + ψ) r i ≤ max (weightedCoeff φ r i) (weightedCoeff ψ r i) := fun i => by
    unfold weightedCoeff; rw [coeff_add, ← max_mul_of_nonneg _ _ (pow_nonneg hr i)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr i)
  exact ⟨fun i => (key i).trans (max_le (hφ.1 i) (hψ.1 i)),
    fun i hi => (key i).trans_lt (max_lt (hφ.2 i (by omega)) (hψ.2 i (by omega)))⟩

theorem weightedCoeff_C_mul (c : Ω) (φ : Polynomial Ω) (i : ℕ) :
    weightedCoeff (Polynomial.C c * φ) r i = ‖c‖ * weightedCoeff φ r i := by
  unfold weightedCoeff; rw [coeff_C_mul, norm_mul, mul_assoc]

theorem IsWeightedCoeffBoundedAbove.C_mul (hr : 0 ≤ r) {φ : Polynomial Ω} {a : ℕ} (hφ : IsWeightedCoeffBoundedAbove φ r a) {c : Ω} (hc : ‖c‖ ≤ 1) :
    IsWeightedCoeffBoundedAbove (Polynomial.C c * φ) r a := by
  have key : ∀ i, weightedCoeff (Polynomial.C c * φ) r i ≤ weightedCoeff φ r i := fun i => by
    rw [weightedCoeff_C_mul]; exact mul_le_of_le_one_left (weightedCoeff_nonneg hr _ _) hc
  exact ⟨fun i => (key i).trans (hφ.1 i), fun i hi => (key i).trans_lt (hφ.2 i hi)⟩

theorem IsLargestIndexOfWeightOne.C_mul (hr : 0 ≤ r) {φ : Polynomial Ω} {a : ℕ} (hφ : IsLargestIndexOfWeightOne φ r a) {c : Ω} (hc : ‖c‖ = 1) :
    IsLargestIndexOfWeightOne (Polynomial.C c * φ) r a :=
  ⟨hφ.1.C_mul hr hc.le, by rw [weightedCoeff_C_mul, hc, one_mul, hφ.2]⟩

theorem isLargestIndexOfWeightOne_one : IsLargestIndexOfWeightOne (1 : Polynomial Ω) r 0 := by
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, by simp [weightedCoeff]⟩
  · unfold weightedCoeff; rw [coeff_one]; split_ifs with h
    · subst h; simp
    · simp
  · unfold weightedCoeff; rw [coeff_one, if_neg (by omega)]; simp

theorem IsLargestIndexOfWeightOne.pow (hr : 0 < r) {φ : Polynomial Ω} {a : ℕ} (hφ : IsLargestIndexOfWeightOne φ r a) (n : ℕ) :
    IsLargestIndexOfWeightOne (φ ^ n) r (n * a) := by
  induction n with
  | zero => simpa using (isLargestIndexOfWeightOne_one : IsLargestIndexOfWeightOne (1 : Polynomial Ω) r 0)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hr hφ

theorem IsLargestIndexOfWeightOne.add_of_isWeightedCoeffBoundedAbove {φ ψ : Polynomial Ω} {a b : ℕ} (hr : 0 ≤ r) (hφ : IsLargestIndexOfWeightOne φ r a) (hψ : IsWeightedCoeffBoundedAbove ψ r b)
    (hab : b < a) : IsLargestIndexOfWeightOne (φ + ψ) r a := by
  refine ⟨by simpa [max_eq_left hab.le] using hφ.1.add hr hψ, ?_⟩
  have h1 : weightedCoeff ψ r a < weightedCoeff φ r a := by rw [hφ.2]; exact hψ.2 a hab
  unfold weightedCoeff at h1 ⊢
  have hra : 0 < r ^ a := by
    rcases (pow_nonneg hr a).lt_or_eq with h | h
    · exact h
    · have := hφ.2; unfold weightedCoeff at this; rw [← h, mul_zero] at this; exact absurd this zero_ne_one
  have h2 : ‖ψ.coeff a‖ < ‖φ.coeff a‖ := lt_of_mul_lt_mul_right h1 hra.le
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne'
  rw [coeff_add, this, max_eq_left h2.le]
  exact hφ.2

theorem isWeightedCoeffBoundedAbove_sum (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) (F : ι → Polynomial Ω) {b : ℕ}
    (h : ∀ i ∈ s, IsWeightedCoeffBoundedAbove (F i) r b) : IsWeightedCoeffBoundedAbove (∑ i ∈ s, F i) r b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [weightedCoeff], fun i _ => by simp [weightedCoeff]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).add hr (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isLargestIndexOfWeightOne_sum_C_mul_pow (hr : 0 < r) {ζ : Polynomial Ω} {i₀ : ℕ} (hζ : IsLargestIndexOfWeightOne ζ r i₀) (hi0 : 1 ≤ i₀)
    {e : Ω} (he : ‖e‖ = 1) {m : ℕ} (hm : 1 ≤ m) (h : ℕ → Ω) {d : ℕ} (hd : 1 ≤ d)
    (hh : ∀ l, ‖h l‖ ≤ 1) (hhd : ‖h d‖ = 1) :
    IsLargestIndexOfWeightOne (∑ l ∈ Finset.range (d + 1), Polynomial.C (h l) * (Polynomial.C e * ζ ^ m) ^ l) r
      (d * (m * i₀)) := by
  have hY : IsLargestIndexOfWeightOne (Polynomial.C e * ζ ^ m) r (m * i₀) := (hζ.pow hr m).C_mul hr.le he
  rw [Finset.sum_range_succ, add_comm]
  refine ((hY.pow hr d).C_mul hr.le hhd).add_of_isWeightedCoeffBoundedAbove hr.le (isWeightedCoeffBoundedAbove_sum hr.le _ _ fun l hl => ?_)
    (b := (d - 1) * (m * i₀)) ?_
  · have hl' := Finset.mem_range.1 hl
    exact (((hY.pow hr l).1).C_mul hr.le (hh l)).mono (Nat.mul_le_mul_right _ (by omega))
  · have : 1 ≤ m * i₀ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : (d - 1) * (m * i₀) + m * i₀ = d * (m * i₀) := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
