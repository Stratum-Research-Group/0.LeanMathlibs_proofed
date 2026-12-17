import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.GaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.ElementarySymmetricRootBounds

namespace Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
open Polynomial
variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

theorem mvPolynomial_eval_le_of_coeff_le (hna : IsNonarchimedean v) {σ : Type*} (f : MvPolynomial σ K) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m, v (f.coeff m) ≤ M) (u : σ → K) (hu : ∀ j, v (u j) ≤ 1) :
    v (MvPolynomial.eval u f) ≤ M := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_induction _ (fun x => v x ≤ M)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) ?_ ?_
  · show v 0 ≤ M
    rw [map_zero]
    exact hM0
  · intro d _
    show v (_ * _) ≤ M
    rw [map_mul, map_prod]
    have hP : ∏ i ∈ d.support, v (u i ^ d i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun i _ => by
        rw [map_pow]
        exact pow_le_one₀ (v.nonneg _) (hu i)
    refine (mul_le_mul_of_nonneg_left hP (v.nonneg _)).trans ?_
    rw [mul_one]
    exact hM d

end Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
