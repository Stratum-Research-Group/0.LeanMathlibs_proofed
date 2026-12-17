import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.AdditiveCoordinateChange
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

open Classical in
noncomputable def occurringDegreeSum (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : ℕ :=
  ∑ l, if VariableOccurs d α l then d l + 1 else 0

lemma occurringDegreeSum_reduced_lt (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hx0 : ∀ l, ¬ VariableOccurs d α l → x l = 0) (hxl₀ : x l₀ ≠ 0) (hb : pivotCoeff p d α x l₀ (d l₀) = 0) :
    occurringDegreeSum (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) < occurringDegreeSum d α := by
  classical
  unfold occurringDegreeSum
  apply Finset.sum_lt_sum
  · intro l _
    by_cases h : l = l₀
    · subst h
      have ha : VariableOccurs d α l := by by_contra hc; exact hxl₀ (hx0 _ hc)
      rw [if_pos ha]
      split_ifs <;> simp [reducedDegrees] <;> omega
    · have e1 : VariableOccurs (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l ↔ VariableOccurs d α l := by simp [VariableOccurs, reducedDegrees, reducedCoeffs, h]
      simp only [e1, reducedDegrees, if_neg h, le_refl]
  · refine ⟨l₀, Finset.mem_univ _, ?_⟩
    have ha : VariableOccurs d α l₀ := by by_contra hc; exact hxl₀ (hx0 _ hc)
    rw [if_pos ha]
    split_ifs with h2
    · obtain ⟨i, hi, hne⟩ := h2
      simp only [reducedDegrees, reducedCoeffs, if_true] at hi hne ⊢
      rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
      · exfalso; apply hne; rw [show i = d l₀ by omega]; exact hb
      · omega
    · omega

lemma evalAdditivePolynomial_eq_zero_of_not_variableOccurs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (h : ∀ l, ¬ VariableOccurs d α l) {R : Type u}
    [CommRing R] [Algebra κ R] (y : Fin s → R) : evalAdditivePolynomial p d α y = 0 := by
  unfold evalAdditivePolynomial
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
  have : α l i = 0 := by
    by_contra hc; exact h l ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hc⟩
  rw [this, map_zero, zero_mul]

lemma coeff_evalAdditivePolynomial_X (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (i : ℕ) (hi : i ≤ d l) :
    coeff (Finsupp.single l (p ^ i)) (evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ)) = α l i := by
  classical
  have hq : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  unfold evalAdditivePolynomial
  simp only [algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_sum, coeff_monomial, mul_one]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg]
    intro h
    rw [Finsupp.single_eq_single_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hj (Nat.pow_right_injective hp.out.two_le h)
    · exact hq _ h
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h
    rw [Finsupp.single_eq_single_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hl' h
    · exact hq _ h
  · intro h; exact absurd (Finset.mem_univ l) h

lemma evalAdditivePolynomial_X_ne_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (h : VariableOccurs d α l) :
    evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ) ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := h
  intro h0; apply hne
  rw [← coeff_evalAdditivePolynomial_X d α l i hi, h0, MvPolynomial.coeff_zero_apply]

theorem hasAdditiveNormalForm_of_exists_variableOccurs : ∀ (n : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ), occurringDegreeSum d α ≤ n → (∃ l, VariableOccurs d α l) →
    HasAdditiveNormalForm p (evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d α hμ hnz
  by_cases hAn : ∀ x : Fin s → κ, (∀ l, ¬ VariableOccurs d α l → x l = 0) →
      ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0
  · exact hasAdditiveNormalForm_of_anisotropic d α hnz hAn
  · push Not at hAn
    obtain ⟨x, hx0, hiso, hxne⟩ := hAn
    classical
    have hT : (Finset.univ.filter fun l => x l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hxne
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l₀, hl₀, hmax'⟩ := Finset.exists_max_image _ d hT
    have hxl₀ : x l₀ ≠ 0 := by simpa using hl₀
    have hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀ := fun l hl => hmax' l (by simpa using hl)
    have heq := evalAdditivePolynomial_coordinateChange d α x l₀ hmax hiso
    have hb := pivotCoeff_eq_zero_of_sum_eq_zero d α x l₀ hmax hiso
    have hlt := occurringDegreeSum_reduced_lt d α x l₀ hx0 hxl₀ hb
    have hback : aeval (coordinateChangeInv p d x l₀) (evalAdditivePolynomial p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) (X : Fin s → MvPolynomial (Fin s) κ)) =
        evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ) := by
      rw [← heq, map_evalAdditivePolynomial]
      congr 1; funext l; exact aeval_coordinateChangeInv_coordinateChange d x l₀ hxl₀ l
    have hnz₂ : ∃ l, VariableOccurs (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l := by
      by_contra hno
      push Not at hno
      obtain ⟨l, hl⟩ := hnz
      apply evalAdditivePolynomial_X_ne_zero d α l hl
      rw [← hback, evalAdditivePolynomial_eq_zero_of_not_variableOccurs _ _ hno, map_zero]
    have hG := ih _ (lt_of_lt_of_le hlt hμ) _ _ le_rfl hnz₂
    have hG2 := hasAdditiveNormalForm_aeval_of_isAdditive p _ hG (coordinateChangeInv p d x l₀) (coordinateChange p d x l₀) (aeval_coordinateChange_coordinateChangeInv d x l₀ hxl₀)
      (aeval_coordinateChangeInv_coordinateChange d x l₀ hxl₀) (isAdditive_coordinateChangeInv d x l₀)
    rwa [hback] at hG2

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm
