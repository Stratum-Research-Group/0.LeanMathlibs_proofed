import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.SemistableChartExamples
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.Examples

open Polynomial in
theorem dvd_of_linear {A K : Type*} [CommRing A] [IsDomain A] [Field K] (ι : A →+* K)
    (hι : Function.Injective ι) (m π : A) (hm : m ≠ 0) (hreg : ∀ a : A, m ∣ a * π → m ∣ a) :
    ∀ (n : ℕ) (F : A[X]), F.natDegree ≤ n → F.eval₂ ι (ι π / ι m) = 0 → (C m * X - C π) ∣ F := by
  have hm' : ι m ≠ 0 := fun h => hm (hι (by rw [h, map_zero]))
  have hpow : ∀ (e : ℕ) (a : A), m ∣ a * π ^ e → m ∣ a := by
    intro e
    induction e with
    | zero => intro a h; simpa using h
    | succ e ihe => intro a h; exact ihe a (hreg _ (by rwa [pow_succ, ← mul_assoc] at h))
  have hg0 : (C m * X - C π : A[X]).eval₂ ι (ι π / ι m) = 0 := by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    field_simp
    ring
  intro n
  induction n with
  | zero =>
    intro F hF h0
    have hC := eq_C_of_natDegree_le_zero hF
    rw [hC, eval₂_C] at h0
    have h1 : F.coeff 0 = 0 := hι (by rw [h0, map_zero])
    rw [hC, h1, C_0]; exact dvd_zero _
  | succ n ih =>
    intro F hF h0
    by_cases hn : F.natDegree ≤ n
    · exact ih F hn h0
    have hd : F.natDegree = n + 1 := by omega
    have hroot : (scaleRoots F m).IsRoot π := by
      have h1 := scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero hι h0 (mem_nonZeroDivisors_of_ne_zero hm)
      rw [eval₂_hom] at h1
      exact hι (by rw [h1, map_zero])
    have hdvd : m ∣ F.coeff (n + 1) * π ^ (n + 1) := by
      have h1 := dvd_term_of_isRoot_of_dvd_terms (p := m) (n + 1) hroot (fun j hj => ?_)
      · rwa [coeff_scaleRoots, hd, Nat.sub_self, pow_zero, mul_one] at h1
      · rw [coeff_scaleRoots, hd]
        rcases lt_or_gt_of_ne hj with h | h
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self m (by omega)) _) _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    obtain ⟨h, hh⟩ := hpow _ _ hdvd
    have hqg : C (m * h) * X ^ (n + 1) - C (π * h) * X ^ n = (C m * X - C π) * (C h * X ^ n) := by
      rw [C_mul, C_mul, pow_succ]; ring
    have hF' : (F - (C (m * h) * X ^ (n + 1) - C (π * h) * X ^ n)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg (by omega : N ≠ n)]
      by_cases hN1 : N = n + 1
      · rw [if_pos hN1, hN1, hh]; ring
      · rw [if_neg hN1, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    have h0' : (F - (C (m * h) * X ^ (n + 1) - C (π * h) * X ^ n)).eval₂ ι (ι π / ι m) = 0 := by
      rw [eval₂_sub, h0, hqg, eval₂_mul, hg0, zero_mul, sub_zero]
    have h1 := ih _ hF' h0'
    have h2 : (C m * X - C π) ∣ C (m * h) * X ^ (n + 1) - C (π * h) * X ^ n := ⟨_, hqg⟩
    simpa using dvd_add h1 h2

theorem isRegular_of_isMonomial {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} (s : σ →₀ ℕ) (π : O) (hπ : π ≠ 0)
    (a : MvPolynomial σ O) (h : MvPolynomial.monomial s (1 : O) ∣ a * MvPolynomial.C π) :
    MvPolynomial.monomial s (1 : O) ∣ a := by
  rw [MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext d
  by_cases hd : s ≤ d
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hd, MvPolynomial.coeff_zero_apply]
  · have h1 := congrArg (MvPolynomial.coeff d) h
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hd, mul_comm a (MvPolynomial.C π),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at h1
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hd, MvPolynomial.coeff_zero_apply]
    exact (mul_eq_zero.1 h1).resolve_left hπ

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) (π : vC.integer)
  {r : ℕ} (x : Fin r → L)

noncomputable def exampleVariables : Fin (r + 1) → L := Fin.cons (algebraMap C L (π : C) / ∏ i, x i) x

noncomputable def exampleHomAtZero : MvPolynomial (Fin (r + 1)) vC.integer →ₐ[vC.integer] L :=
  MvPolynomial.aeval (exampleVariables vC π x)

theorem standardSemistableRingBaseMap_relation (hx : ∏ i, x i ≠ 0) : exampleHomAtZero vC π x (exampleRelation vC.integer r π) = 0 := by
  have h1 : exampleHomAtZero vC π x (exampleRelation vC.integer r π) = ∏ i, exampleVariables vC π x i - algebraMap C L (π : C) := by
    unfold exampleHomAtZero exampleRelation
    rw [map_sub, map_prod, MvPolynomial.aeval_C]
    simp only [MvPolynomial.aeval_X]
    rfl
  rw [h1, Fin.prod_univ_succ]
  simp only [exampleVariables, Fin.cons_zero, Fin.cons_succ]
  rw [div_mul_cancel₀ _ hx, sub_self]

theorem standardSemistableRingBaseMap_span (hx : ∏ i, x i ≠ 0) : ∀ a ∈ Ideal.span {exampleRelation vC.integer r π}, exampleHomAtZero vC π x a = 0 := by
  intro a ha
  have h : Ideal.span {exampleRelation vC.integer r π} ≤ RingHom.ker (exampleHomAtZero vC π x) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact standardSemistableRingBaseMap_relation vC π x hx
  exact h ha

noncomputable def exampleHom (hx : ∏ i, x i ≠ 0) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vC.integer r π →ₐ[vC.integer] L :=
  Ideal.Quotient.liftₐ _ (exampleHomAtZero vC π x) (standardSemistableRingBaseMap_span vC π x hx)

theorem standardSemistableRingMap_mk (hx : ∏ i, x i ≠ 0) (F : MvPolynomial (Fin (r + 1)) vC.integer) :
    exampleHom vC π x hx (Ideal.Quotient.mk _ F) = exampleHomAtZero vC π x F := rfl

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.Examples
