import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.Linearization
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

open Classical in
noncomputable def multiplicity (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : ℕ :=
  ∑ l, if action d α l then d l + 1 else 0

lemma multiplicity_lt (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hx0 : ∀ l, ¬ action d α l → x l = 0) (hxl₀ : x l₀ ≠ 0) (hb : shift p d α x l₀ (d l₀) = 0) :
    multiplicity (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) < multiplicity d α := by
  classical
  unfold multiplicity
  apply Finset.sum_lt_sum
  · intro l _
    by_cases h : l = l₀
    · subst h
      have ha : action d α l := by by_contra hc; exact hxl₀ (hx0 _ hc)
      rw [if_pos ha]
      split_ifs <;> simp [degreeTwoPart] <;> omega
    · have e1 : action (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) l ↔ action d α l := by simp [action, degreeTwoPart, secondCoefficient, h]
      simp only [e1, degreeTwoPart, if_neg h, le_refl]
  · refine ⟨l₀, Finset.mem_univ _, ?_⟩
    have ha : action d α l₀ := by by_contra hc; exact hxl₀ (hx0 _ hc)
    rw [if_pos ha]
    split_ifs with h2
    · obtain ⟨i, hi, hne⟩ := h2
      simp only [degreeTwoPart, secondCoefficient, if_true] at hi hne ⊢
      rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
      · exfalso; apply hne; rw [show i = d l₀ by omega]; exact hb
      · omega
    · omega

lemma reduction_eq_self_of_not_mem (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (h : ∀ l, ¬ action d α l) {R : Type u}
    [CommRing R] [Algebra κ R] (y : Fin s → R) : addOne p d α y = 0 := by
  unfold addOne
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
  have : α l i = 0 := by
    by_contra hc; exact h l ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hc⟩
  rw [this, map_zero, zero_mul]

lemma coeff_reduction_X (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (i : ℕ) (hi : i ≤ d l) :
    coeff (Finsupp.single l (p ^ i)) (addOne p d α (X : Fin s → MvPolynomial (Fin s) κ)) = α l i := by
  classical
  have hq : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  unfold addOne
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

lemma reduction_ne_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (h : action d α l) :
    addOne p d α (X : Fin s → MvPolynomial (Fin s) κ) ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := h
  intro h0; apply hne
  rw [← coeff_reduction_X d α l i hi, h0, MvPolynomial.coeff_zero_apply]

theorem reduction_isAdditive : ∀ (n : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ), multiplicity d α ≤ n → (∃ l, action d α l) →
    group p (addOne p d α (X : Fin s → MvPolynomial (Fin s) κ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d α hμ hnz
  by_cases hAn : ∀ x : Fin s → κ, (∀ l, ¬ action d α l → x l = 0) →
      ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0
  · exact finite_support_reduction d α hnz hAn
  · push Not at hAn
    obtain ⟨x, hx0, hiso, hxne⟩ := hAn
    classical
    have hT : (Finset.univ.filter fun l => x l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hxne
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l₀, hl₀, hmax'⟩ := Finset.exists_max_image _ d hT
    have hxl₀ : x l₀ ≠ 0 := by simpa using hl₀
    have hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀ := fun l hl => hmax' l (by simpa using hl)
    have heq := reduction_eq d α x l₀ hmax hiso
    have hb := natDegree_reduction_eq d α x l₀ hmax hiso
    have hlt := multiplicity_lt d α x l₀ hx0 hxl₀ hb
    have hback : aeval (residueCharacter p d x l₀) (addOne p (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) (X : Fin s → MvPolynomial (Fin s) κ)) =
        addOne p d α (X : Fin s → MvPolynomial (Fin s) κ) := by
      rw [← heq, aeval_reduction]
      congr 1; funext l; exact linearize_delinearize d x l₀ hxl₀ l
    have hnz₂ : ∃ l, action (degreeTwoPart d l₀) (secondCoefficient p d α x l₀) l := by
      by_contra hno
      push Not at hno
      obtain ⟨l, hl⟩ := hnz
      apply reduction_ne_zero d α l hl
      rw [← hback, reduction_eq_self_of_not_mem _ _ hno, map_zero]
    have hG := ih _ (lt_of_lt_of_le hlt hμ) _ _ le_rfl hnz₂
    have hG2 := reduction_comp p _ hG (residueCharacter p d x l₀) (residueMap p d x l₀) (delinearize_linearize d x l₀ hxl₀)
      (linearize_delinearize d x l₀ hxl₀) (isAdditive_linearize d x l₀)
    rwa [hback] at hG2

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm
