import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.DegreeSlices
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}

theorem eval₂_mem_adjoinOthers {G : MvPolynomial (Fin j) K₀} (χ : Fin j → K) {i₀ : Fin j}
    (hG : ∀ m, G.coeff m ≠ 0 → m i₀ = 0) :
    MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ G ∈ adjoinOthers K₀ χ i₀ := by
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem fun m hm => mul_mem (mem_adjoinOthers_of_mem K₀ χ i₀ (G.coeff m).2) ?_
  refine prod_mem fun a ha => pow_mem ?_ _
  have ha' : a ≠ i₀ := by
    rintro rfl
    exact (Finsupp.mem_support_iff.1 ha) (hG m (MvPolynomial.mem_support_iff.1 hm))
  exact mem_adjoinOthers_of_ne K₀ χ ha'

noncomputable def toUnivariate (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) : MvPolynomial Unit (adjoinOthers K₀ χ i₀) :=
  ∑ n ∈ Finset.range (degreeInVar F i₀ + 1), MvPolynomial.monomial (Finsupp.single () n)
    ⟨MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (sliceOfDegree F i₀ n), eval₂_mem_adjoinOthers χ (fun _ h => (coeff_update_ne_zero_of_coeff_sliceOfDegree_ne_zero h).1)⟩

theorem eval₂_toUnivariate (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) :
    MvPolynomial.eval₂ ((adjoinOthers K₀ χ i₀).val : adjoinOthers K₀ χ i₀ →+* K) (fun _ => χ i₀) (toUnivariate F χ i₀) =
      MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F := by
  conv_rhs => rw [eq_sum_sliceOfDegree_mul_X_pow F i₀]
  unfold toUnivariate
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Finsupp.prod_single_index (h := fun (_ : Unit) (e : ℕ) => χ i₀ ^ e) (pow_zero _)]
  rfl

theorem coeff_toUnivariate (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) (n : ℕ) (hn : n ≤ degreeInVar F i₀) :
    ((MvPolynomial.coeff (Finsupp.single () n) (toUnivariate F χ i₀) : adjoinOthers K₀ χ i₀) : K) =
      MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (sliceOfDegree F i₀ n) := by
  classical
  unfold toUnivariate
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single n]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hb (Finsupp.single_injective () h)
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h

end Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
