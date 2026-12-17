import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ComponentHoms
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r where
  toFun := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n
  map_zero' := by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component]
  map_add' f g := by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, single_add]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom n f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n f := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_of_ne {n m : Fin r → ℤ} (h : n ≠ m) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 := by
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, Finsupp.single_apply, Ne.symm h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_self (m : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single m c := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {H : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hH : ∀ x ∈ H, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ Submodule.span R H) :
    ∀ z ∈ Submodule.span R H, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n z ∈ Submodule.span R H := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hH x hx
  | zero => intro n; rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => intro n; rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, map_add]; exact Submodule.add_mem _ (ha n) (hb n)
  | smul c a _ ha =>
    intro n
    rw [Subalgebra.smul_def, smul_eq_mul, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Finset.sum_mul, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous n a (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component i _), mul_comm]
    have := Submodule.smul_mem _ (⟨_, hR _ c.2 i⟩ : R) (ha (n - i))
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mul_mem_span_products {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hN : ∀ x ∈ N, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ N)
    {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ N) (hy : y ∈ N) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n (x * y) ∈ Submodule.span R (Set.image2 (· * ·) N N) := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component x, Finset.sum_mul, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.componentHom_apply, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous n y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component i _), mul_comm]
  exact Submodule.subset_span ⟨_, hN x hx i, _, hN y hy (n - i), rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span_products {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hN : ∀ x ∈ N, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ N) :
    ∀ z ∈ Submodule.span R (Set.image2 (· * ·) N N), ∀ n,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n z ∈ Submodule.span R (Set.image2 (· * ·) N N) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span hR (by rintro _ ⟨x, hx, y, hy, rfl⟩ n; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mul_mem_span_products hN hx hy n)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ComponentHoms
