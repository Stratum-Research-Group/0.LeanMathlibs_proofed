import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) : f = single m (f.coeff m) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [coeff_single, Finsupp.single_apply]
  by_cases ha : m = a
  · subst ha; simp
  · rw [if_neg ha]
    by_contra hne
    have : a ∈ (f.coeff.support : Set (Fin r → ℤ)) := by simpa using hne
    exact ha (h this).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single (m : Fin r → ℤ) (a : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  classical
  intro x hx
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, coeff_single, Finsupp.single_apply] at hx
  split_ifs at hx with h
  · exact h.symm
  · exact absurd rfl hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {a b : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f a) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f * g) (a + b) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hf, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hg, single_mul_single]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coeff_eq_zero_of_homogeneous {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {a m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f a) (hm : m ≠ a) : f.coeff m = 0 := by
  by_contra hne
  have : m ∈ (f.coeff.support : Set (Fin r → ℤ)) := by simpa using hne
  exact hm (hf this)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_homogeneous (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (-n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_coeff_mul (f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    (single n ((f * g).coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
      if a + b = n then single a (f.coeff a) * single b (g.coeff b) else 0 := by
  classical
  rw [coeff_mul, Finsupp.sum, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs with h
  · rw [singleAddHom_apply, single_mul_single, h]
  · simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent (c : k) : algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) c = single 0 (algebraMap k K c) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.adjoin_graded (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hS : ∀ x ∈ S, ∀ n, (single n (x.coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k S) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (Algebra.adjoin k S) := by
  classical
  intro f hf n
  induction hf using Algebra.adjoin_induction generalizing n with
  | mem x hx => exact hS x hx n
  | algebraMap c =>
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent]; exact Subalgebra.algebraMap_mem _ c
    · rw [single_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [coeff_add, Finsupp.add_apply, single_add]; exact Subalgebra.add_mem _ (hx n) (hy n)
  | mul x y _ _ hx hy =>
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_coeff_mul]
    refine Subalgebra.sum_mem _ (fun a _ => Subalgebra.sum_mem _ (fun b _ => ?_))
    split_ifs
    · exact Subalgebra.mul_mem _ (hx a) (hy b)
    · exact Subalgebra.zero_mem _

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
