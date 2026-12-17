import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdditivePolynomial
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma degree_sum_le {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ κ) (d : ℕ)
    (h : ∀ i ∈ s, (g i).totalDegree ≤ d) : (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma shift_sub_degree_mono {n : ℕ} (b : Fin n → κ) (s : Fin n →₀ ℕ) (a : κ) :
    (shift b (MvPolynomial.monomial s a) - MvPolynomial.monomial s a).totalDegree ≤
      (MvPolynomial.monomial s a : MvPolynomial (Fin n) κ).totalDegree - 1 := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun q => (shift b q - q).totalDegree ≤ q.totalDegree - 1) ?_ ?_ s a
  · intro a
    simp [shift]
  · intro p i hp
    by_cases hp0 : p = 0
    · simp [hp0, shift]
    have hdeg : (p * MvPolynomial.X i).totalDegree = p.totalDegree + 1 := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 (MvPolynomial.X_ne_zero i),
        MvPolynomial.totalDegree_X]
    have he : shift b (p * MvPolynomial.X i) - p * MvPolynomial.X i =
        (shift b p - p) * (MvPolynomial.X i + MvPolynomial.C (b i)) +
          p * MvPolynomial.C (b i) := by
      simp only [shift, map_mul, MvPolynomial.aeval_X]
      ring
    rw [he, hdeg, Nat.add_sub_cancel]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 : (MvPolynomial.X i + MvPolynomial.C (b i) :
          MvPolynomial (Fin n) κ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]
          omega
      by_cases h : p.totalDegree = 0
      · have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
        have h2 : shift b p - p = 0 := by
          rw [hc]
          simp [shift]
        rw [h2, zero_mul, MvPolynomial.totalDegree_zero]
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]
      omega

lemma shift_sub_degree {n : ℕ} (b : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    (shift b f - f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [shift, map_sum, ← Finset.sum_sub_distrib]
  apply degree_sum_le
  intro s hs
  refine (shift_sub_degree_mono b s (MvPolynomial.coeff s f)).trans ?_
  apply Nat.sub_le_sub_right
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
