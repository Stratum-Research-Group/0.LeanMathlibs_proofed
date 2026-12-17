import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
section
open AddMonoidAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single n (f.coeff n)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f n) n := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : f = ∑ n ∈ f.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f n :=
  (sum_coeff_single f).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add (f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f + g) n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f n + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component g n := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, coeff_add, Finsupp.add_apply, single_add]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n = 0 := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.componentAddHom (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r where
  toFun f := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f n
  map_zero' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero n
  map_add' f g := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add f g n

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (∑ i ∈ s, f i) n = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f i) n :=
  map_sum (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.componentAddHom (K := K) n) f s

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) : f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f m := by
  classical
  rw [← coeff_inj]
  ext x
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
  rw [coeff_single, Finsupp.single_apply]
  by_cases hx : m = x
  · subst hx; simp
  · rw [if_neg hx]
    by_contra hne
    exact hx (h (Finsupp.mem_support_iff.mpr hne)).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous (b y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree y m) (w : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b * y) w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component b (w - m) * y := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous y m hy]
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, single_mul_single, coeff_mul_single_apply, sub_eq_add_neg, neg_add_cancel_right]

variable (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) :
    P = Ideal.span {x : R | x ∈ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} := by
  apply le_antisymm
  · intro f hf
    have hf' : f = ∑ n ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR f f.2 n⟩ : R) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components _
    rw [hf']
    apply Ideal.sum_mem
    intro n _
    apply Ideal.subset_span
    exact ⟨hP f hf n _, n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _⟩
  · rw [Ideal.span_le]
    intro x hx
    exact hx.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_component_not_mem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) {s : R} (hs : s ∉ P) :
    ∃ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s s.2 n⟩ : R) ∉ P := by
  by_contra h
  push Not at h
  apply hs
  have hs' : s = ∑ n ∈ (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s s.2 n⟩ : R) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components _
  rw [hs']
  exact Ideal.sum_mem _ (fun n _ => h n)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
