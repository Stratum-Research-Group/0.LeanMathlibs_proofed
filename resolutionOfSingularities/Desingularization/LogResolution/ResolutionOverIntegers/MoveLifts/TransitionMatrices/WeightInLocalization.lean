import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u w

namespace TorsorGrading

open MvPolynomial

section
variable {A : Type w} [CommRing A] {W : Type} [AddCommGroup W] (H : W → AddSubgroup A) {σ : Type}

def HasCoeffsOfWeight (w₀ : W) (P : MvPolynomial σ A) : Prop := ∀ d, P.coeff d ∈ H w₀

def HasWeightInLocalization (h : MvPolynomial σ A) (w₀ : W) (y : Localization.Away h) : Prop :=
  ∃ (m : ℕ) (P : MvPolynomial σ A), HasCoeffsOfWeight H w₀ P ∧ y * algebraMap _ _ h ^ m = algebraMap _ _ P

variable {H}
variable (hmul : ∀ w₁ w₂ x y, x ∈ H w₁ → y ∈ H w₂ → x * y ∈ H (w₁ + w₂))
include hmul

theorem hasCoeffsOfWeight_mul {w₁ w₂ : W} {P Q : MvPolynomial σ A} (hP : HasCoeffsOfWeight H w₁ P) (hQ : HasCoeffsOfWeight H w₂ Q) :
    HasCoeffsOfWeight H (w₁ + w₂) (P * Q) := by
  classical
  intro d
  rw [coeff_mul]
  exact AddSubgroup.sum_mem _ fun x _ => hmul _ _ _ _ (hP _) (hQ _)

theorem hasCoeffsOfWeight_pow {P : MvPolynomial σ A} (h1 : (1 : A) ∈ H 0) (hP : HasCoeffsOfWeight H 0 P) (k : ℕ) : HasCoeffsOfWeight H 0 (P ^ k) := by
  classical
  induction k with
  | zero =>
    intro d; rw [pow_zero, coeff_one]; split_ifs
    · exact h1
    · exact zero_mem _
  | succ k ih => rw [pow_succ]; simpa using hasCoeffsOfWeight_mul hmul ih hP

omit hmul in
theorem hasCoeffsOfWeight_add {w₀ : W} {P Q : MvPolynomial σ A} (hP : HasCoeffsOfWeight H w₀ P) (hQ : HasCoeffsOfWeight H w₀ Q) : HasCoeffsOfWeight H w₀ (P + Q) :=
  fun d => by rw [MvPolynomial.coeff_add_apply]; exact add_mem (hP d) (hQ d)

omit hmul in
theorem hasCoeffsOfWeight_neg {w₀ : W} {P : MvPolynomial σ A} (hP : HasCoeffsOfWeight H w₀ P) : HasCoeffsOfWeight H w₀ (-P) :=
  fun d => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP d)

omit hmul in
theorem hasCoeffsOfWeight_zero (w₀ : W) : HasCoeffsOfWeight H w₀ (0 : MvPolynomial σ A) := fun d => by rw [MvPolynomial.coeff_zero_apply]; exact zero_mem _

variable {h : MvPolynomial σ A} (hh : HasCoeffsOfWeight H 0 h) (h0 : constantCoeff h = 1)
include hh h0

theorem one_mem_grade_zero : (1 : A) ∈ H 0 := by
  have := hh 0; rwa [← constantCoeff_eq, h0] at this

theorem hasWeightInLocalization_algebraMap {w₀ : W} {P : MvPolynomial σ A} (hP : HasCoeffsOfWeight H w₀ P) : HasWeightInLocalization H h w₀ (algebraMap _ _ P) :=
  ⟨0, P, hP, by simp⟩

theorem hasWeightInLocalization_add {w₀ : W} {y y' : Localization.Away h} (hy : HasWeightInLocalization H h w₀ y) (hy' : HasWeightInLocalization H h w₀ y') : HasWeightInLocalization H h w₀ (y + y') := by
  obtain ⟨m, P, hP, e⟩ := hy
  obtain ⟨m', P', hP', e'⟩ := hy'
  refine ⟨m + m', P * h ^ m' + P' * h ^ m, hasCoeffsOfWeight_add (by simpa using hasCoeffsOfWeight_mul hmul hP (hasCoeffsOfWeight_pow hmul (one_mem_grade_zero hmul hh h0) hh m'))
    (by simpa using hasCoeffsOfWeight_mul hmul hP' (hasCoeffsOfWeight_pow hmul (one_mem_grade_zero hmul hh h0) hh m)), ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e, ← e']; ring

theorem hasWeightInLocalization_mul {w₁ w₂ : W} {y y' : Localization.Away h} (hy : HasWeightInLocalization H h w₁ y) (hy' : HasWeightInLocalization H h w₂ y') : HasWeightInLocalization H h (w₁ + w₂) (y * y') := by
  obtain ⟨m, P, hP, e⟩ := hy
  obtain ⟨m', P', hP', e'⟩ := hy'
  refine ⟨m + m', P * P', hasCoeffsOfWeight_mul hmul hP hP', ?_⟩
  rw [map_mul, ← e, ← e']; ring

theorem hasWeightInLocalization_neg {w₀ : W} {y : Localization.Away h} (hy : HasWeightInLocalization H h w₀ y) : HasWeightInLocalization H h w₀ (-y) := by
  obtain ⟨m, P, hP, e⟩ := hy
  exact ⟨m, -P, hasCoeffsOfWeight_neg hP, by rw [map_neg, ← e]; ring⟩

theorem hasWeightInLocalization_zero (w₀ : W) : HasWeightInLocalization H h w₀ 0 := ⟨0, 0, hasCoeffsOfWeight_zero w₀, by simp⟩

theorem hasWeightInLocalization_one : HasWeightInLocalization H h 0 1 := by
  have := hasWeightInLocalization_algebraMap hmul hh h0 (P := 1) (fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact one_mem_grade_zero hmul hh h0
    · exact zero_mem _)
  rwa [map_one] at this

theorem hasWeightInLocalization_pow {w₀ : W} {y : Localization.Away h} (hy : HasWeightInLocalization H h w₀ y) (k : ℕ) : HasWeightInLocalization H h (k • w₀) (y ^ k) := by
  induction k with
  | zero => simpa using hasWeightInLocalization_one hmul hh h0
  | succ k ih => rw [pow_succ, succ_nsmul]; exact hasWeightInLocalization_mul hmul hh h0 ih hy

theorem hasWeightInLocalization_sum {ι : Type*} (s : Finset ι) {w₀ : W} (f : ι → Localization.Away h) (hf : ∀ i ∈ s, HasWeightInLocalization H h w₀ (f i)) :
    HasWeightInLocalization H h w₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightInLocalization_zero hmul hh h0 w₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeightInLocalization_add hmul hh h0 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem hasWeightInLocalization_prod_of_weight_zero {ι : Type*} (s : Finset ι) (f : ι → Localization.Away h) (hf : ∀ i ∈ s, HasWeightInLocalization H h 0 (f i)) :
    HasWeightInLocalization H h 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightInLocalization_one hmul hh h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using hasWeightInLocalization_mul hmul hh h0 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
