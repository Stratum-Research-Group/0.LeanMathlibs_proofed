import Desingularization.CompleteValuedFields.EvalTsum

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsCoeffBoundedPow (ρ C : ℝ) (n : ℕ) (g : MvPowerSeries σ P) : Prop :=
  ∀ J, ‖coeff J g‖ ≤ C * ρ ^ (n - J.degree)

def HasOrderAtLeast (n : ℕ) (g : MvPowerSeries σ P) : Prop := ∀ J : σ →₀ ℕ, J.degree < n → coeff J g = 0

variable {ρ C D : ℝ} {n m : ℕ} {g h : MvPowerSeries σ P}

lemma IsCoeffBoundedPow.antitone_exponent (hg : IsCoeffBoundedPow ρ C n g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) (hm : m ≤ n) :
    IsCoeffBoundedPow ρ C m g := fun J => (hg J).trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC)

lemma IsCoeffBoundedPow.mono_const (hg : IsCoeffBoundedPow ρ C n g) (hρ0 : 0 ≤ ρ) (hCD : C ≤ D) : IsCoeffBoundedPow ρ D n g := fun J =>
  (hg J).trans (mul_le_mul_of_nonneg_right hCD (pow_nonneg hρ0 _))

lemma IsCoeffBoundedPow.add (hg : IsCoeffBoundedPow ρ C n g) (hh : IsCoeffBoundedPow ρ C n h) : IsCoeffBoundedPow ρ C n (g + h) := fun J => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg J) (hh J))

lemma IsCoeffBoundedPow.neg (hg : IsCoeffBoundedPow ρ C n g) : IsCoeffBoundedPow ρ C n (-g) := fun J => by
  rw [map_neg, norm_neg]
  exact hg J

lemma IsCoeffBoundedPow.sub (hg : IsCoeffBoundedPow ρ C n g) (hh : IsCoeffBoundedPow ρ C n h) : IsCoeffBoundedPow ρ C n (g - h) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

lemma IsCoeffBoundedPow.mul [DecidableEq σ] (hg : IsCoeffBoundedPow ρ C n g) (hh : IsCoeffBoundedPow ρ D m h) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : IsCoeffBoundedPow ρ (C * D) (n + m) (g * h) := fun J => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hC hD) (pow_nonneg hρ0 _)) fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  rw [norm_mul]
  calc ‖coeff x.1 g‖ * ‖coeff x.2 h‖ ≤ (C * ρ ^ (n - x.1.degree)) * (D * ρ ^ (m - x.2.degree)) :=
        mul_le_mul (hg _) (hh _) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hρ0 _))
    _ = C * D * ρ ^ ((n - x.1.degree) + (m - x.2.degree)) := by rw [pow_add]; ring
    _ ≤ C * D * ρ ^ (n + m - J.degree) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (mul_nonneg hC hD)

lemma IsCoeffBoundedPow.pow [DecidableEq σ] (hg : IsCoeffBoundedPow ρ C n g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) (k : ℕ) :
    IsCoeffBoundedPow ρ (C ^ k) (n * k) (g ^ k) := by
  induction k with
  | zero =>
    intro J
    rw [pow_zero, pow_zero, Nat.mul_zero, Nat.zero_sub, pow_zero, one_mul, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ih.mul hg hρ0 hρ1 (pow_nonneg hC _) hC

lemma isCoeffBoundedPow_exponent_zero_iff : IsCoeffBoundedPow ρ C 0 g ↔ ∀ J, ‖coeff J g‖ ≤ C := by simp [IsCoeffBoundedPow]

lemma isCoeffBoundedPow_exponent_zero_of_norm_coeff_le {A : ℝ} (hb : ∀ J, ‖coeff J g‖ ≤ A) : IsCoeffBoundedPow ρ A 0 g := isCoeffBoundedPow_exponent_zero_iff.2 hb

lemma isCoeffBoundedPow_of_hasOrderAtLeast (hb : ∀ J, ‖coeff J g‖ ≤ C) (hs : HasOrderAtLeast n g) (hρ0 : 0 ≤ ρ) : IsCoeffBoundedPow ρ C n g :=
    fun J => by
  by_cases hJ : J.degree < n
  · rw [hs J hJ, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hb J)) (pow_nonneg hρ0 _)
  · rw [show n - J.degree = 0 by omega, pow_zero, mul_one]
    exact hb J

lemma HasOrderAtLeast.mul_left [DecidableEq σ] (hh : HasOrderAtLeast n h) (g : MvPowerSeries σ P) : HasOrderAtLeast n (g * h) :=
  fun J hJ => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have : x.2.degree ≤ J.degree := by rw [← hx', map_add]; omega
    rw [hh x.2 (by omega), mul_zero]

lemma eq_zero_of_forall_isCoeffBoundedPow (h : ∀ N, IsCoeffBoundedPow ρ C N g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : g = 0 := by
  ext J
  rw [map_zero, ← norm_le_zero_iff]
  have ht : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht fun k => by
    have := h (J.degree + k) J
    rwa [show J.degree + k - J.degree = k by omega] at this

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
