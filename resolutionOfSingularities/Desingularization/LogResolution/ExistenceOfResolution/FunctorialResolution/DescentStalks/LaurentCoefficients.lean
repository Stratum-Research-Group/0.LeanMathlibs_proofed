import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.LaurentCoefficients
open scoped BigOperators

universe u

section

variable {K' K'' : Type u} [Field K'] [Field K''] [Algebra K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.coeff_eq_zero_of_laurent_sum_eq_zero {T : K''} (hT : Transcendental K' T) (s : Finset ℤ) (c : ℤ → K')
    (h : ∑ l ∈ s, algebraMap K' K'' (c l) * T ^ l = 0) : ∀ l ∈ s, c l = 0 := by
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hT (isAlgebraic_zero)
  set N : ℕ := ∑ l ∈ s, l.natAbs with hN
  have hle : ∀ l ∈ s, 0 ≤ l + (N : ℤ) := by
    intro l hl
    have h1 : l.natAbs ≤ N :=
      Finset.single_le_sum (f := fun l : ℤ => l.natAbs) (fun _ _ => Nat.zero_le _) hl
    have h2 : -(l.natAbs : ℤ) ≤ l := by omega
    omega
  let P : Polynomial K' := ∑ l ∈ s, Polynomial.C (c l) * Polynomial.X ^ (l + (N : ℤ)).toNat
  have hP : Polynomial.aeval T P = 0 := by
    have : Polynomial.aeval T P = (∑ l ∈ s, algebraMap K' K'' (c l) * T ^ l) * T ^ (N : ℤ) := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [mul_assoc, ← zpow_add₀ hT0, ← zpow_natCast, Int.toNat_of_nonneg (hle l hl)]
    rw [this, h, zero_mul]
  have hP0 : P = 0 := by
    by_contra hne
    exact hT ⟨P, hne, hP⟩
  intro l hl
  have hc := congrArg (fun Q : Polynomial K' => Q.coeff (l + (N : ℤ)).toNat) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single l] at hc
  · simpa using hc
  · intro l' hl' hne
    have e1 := Int.toNat_of_nonneg (hle l hl)
    have e2 := Int.toNat_of_nonneg (hle l' hl')
    rw [if_neg]
    intro heq
    apply hne
    have : l' + (N : ℤ) = l + (N : ℤ) := by rw [← e1, ← e2, heq]
    omega
  · intro h'
    exact absurd hl h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.weight_components_eq_of_sum_eq {T : K''} (hT : Transcendental K' T) (y : K') (A B : ℤ → K'') (F : Finset ℤ)
    (hA : ∀ l, ∃ α : K', A l = algebraMap K' K'' α * T ^ l)
    (hB : ∀ l, ∃ β : K', B l = algebraMap K' K'' β * T ^ l)
    (hA0 : ∀ l ∉ F, A l = 0) (hB0 : ∀ l ∉ F, B l = 0)
    (h : algebraMap K' K'' y * ∑ l ∈ F, B l = ∑ l ∈ F, A l) :
    ∀ l, algebraMap K' K'' y * B l = A l := by
  choose α hα using hA
  choose β hβ using hB
  intro l
  by_cases hl : l ∈ F
  · have hsum : ∑ l ∈ F, algebraMap K' K'' (y * β l - α l) * T ^ l = 0 := by
      have : ∑ l ∈ F, algebraMap K' K'' (y * β l - α l) * T ^ l =
          algebraMap K' K'' y * ∑ l ∈ F, B l - ∑ l ∈ F, A l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hα l, hβ l, map_sub, map_mul]
        ring
      rw [this, h, sub_self]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.coeff_eq_zero_of_laurent_sum_eq_zero hT F _ hsum l hl
    rw [hα l, hβ l, ← mul_assoc, ← map_mul, sub_eq_zero.1 this]
  · rw [hA0 l hl, hB0 l hl, mul_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.LaurentCoefficients
