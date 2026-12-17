import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CompleteValuedFields.AdditivePolynomial

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ κ) (d : ℕ)
    (h : ∀ i ∈ s, (g i).totalDegree ≤ d) : (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma totalDegree_translate_monomial_sub_le {n : ℕ} (b : Fin n → κ) (s : Fin n →₀ ℕ) (a : κ) :
    (translate b (MvPolynomial.monomial s a) - MvPolynomial.monomial s a).totalDegree ≤
      (MvPolynomial.monomial s a : MvPolynomial (Fin n) κ).totalDegree - 1 := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun q => (translate b q - q).totalDegree ≤ q.totalDegree - 1) ?_ ?_ s a
  · intro a; simp [translate]
  · intro p i hp
    by_cases hp0 : p = 0
    · simp [hp0, translate]
    have hdeg : (p * MvPolynomial.X i).totalDegree = p.totalDegree + 1 := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 (MvPolynomial.X_ne_zero i),
        MvPolynomial.totalDegree_X]
    have he : translate b (p * MvPolynomial.X i) - p * MvPolynomial.X i =
        (translate b p - p) * (MvPolynomial.X i + MvPolynomial.C (b i)) + p * MvPolynomial.C (b i) := by
      simp only [translate, map_mul, MvPolynomial.aeval_X]; ring
    rw [he, hdeg, Nat.add_sub_cancel]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 : (MvPolynomial.X i + MvPolynomial.C (b i) : MvPolynomial (Fin n) κ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; omega
      have h2 : p.totalDegree ≠ 0 ∨ translate b p - p = 0 := by
        by_cases h : p.totalDegree = 0
        · right
          have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
          rw [hc]; simp [translate]
        · left; exact h
      rcases h2 with h2 | h2
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · rw [h2, zero_mul, MvPolynomial.totalDegree_zero]; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]; omega

lemma totalDegree_translate_sub_le {n : ℕ} (b : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    (translate b f - f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [translate, map_sum, ← Finset.sum_sub_distrib]
  apply totalDegree_sum_le
  intro s hs
  refine (totalDegree_translate_monomial_sub_le b s (MvPolynomial.coeff s f)).trans ?_
  apply Nat.sub_le_sub_right
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves
