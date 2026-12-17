import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
open IsLocalRing AddMonoidAlgebra

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.isHomogeneousOfDegree_single (n : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.component_of_isHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x m) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x n = if n = m then x else 0 := by
  by_cases h : n = m
  · subst h
    rw [if_pos rfl]
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous x n hx).symm
  · rw [if_neg h]
    have h0 : x.coeff n = 0 := by
      by_contra h1
      exact h (Set.mem_singleton_iff.mp (hx (Finsupp.mem_support_iff.mpr h1)))
    simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, h0]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.component_mul (a x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a * x) n = ∑ m ∈ a.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x (n - m) := by
  have ha := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components a
  conv_lhs => rw [ha]
  rw [Finset.sum_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous x (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a m) m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component a m), mul_comm]

variable (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.isHomogeneousIdeal_of_components {I : Ideal R} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (h : ∀ f ∈ I, ∀ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR f f.2 n⟩ : R) ∈ I) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I :=
  fun f hf n _ => h f hf n

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.mem_of_components_mem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I : Ideal R} (f : R)
    (h : ∀ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR f f.2 n⟩ : R) ∈ I) : f ∈ I := by
  have hf : f = ∑ n ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR f f.2 n⟩ : R) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components _
  rw [hf]
  exact Ideal.sum_mem _ (fun n _ => h n)

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous f) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f a ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous g b hb]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
  rw [single_mul_single]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.isHomogeneousOfDegree_single _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (p : Ideal R) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p ≤ p := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal
  rw [Ideal.span_le]
  intro x hx
  exact hx.1

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (T : Set R)
    (hT : ∀ x ∈ T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Ideal.span T) := by
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.isHomogeneousIdeal_of_components R hR (fun f hf => ?_)
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro n
    obtain ⟨m, hm⟩ := hT x hx
    by_cases h : n = m
    · have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) = x := by
        apply Subtype.ext
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n = x
        rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.component_of_isHomogeneousOfDegree _ m hm, if_pos h]
      rw [e]
      exact Ideal.subset_span hx
    · have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) = 0 := by
        apply Subtype.ext
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n = 0
        rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.component_of_isHomogeneousOfDegree _ m hm, if_neg h]
      rw [e]
      exact Ideal.zero_mem _
  | zero =>
    intro n
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((0 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR 0 (0 : R).2 n⟩ : R) = 0 := Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero n)
    rw [e]
    exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
    intro n
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((x + y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR (x + y) (x + y).2 n⟩ : R) =
        ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ + ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR y y.2 n⟩ :=
      Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add _ _ n)
    rw [e]
    exact Ideal.add_mem _ (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((a • x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR (a • x) (a • x).2 n⟩ : R) =
        ∑ m ∈ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support,
          (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m, hR a a.2 m⟩ : R) * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n - m), hR x x.2 (n - m)⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.component_mul _ _ n
    rw [e]
    exact Ideal.sum_mem _ (fun m _ => Ideal.mul_mem_left _ _ (hx (n - m)))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (p : Ideal R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p) :=
  _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R hR _ (fun _ hx => hx.2)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I p : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (h : I ≤ p) : I ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR I hI]
  exact Ideal.span_mono (fun x hx => ⟨h hx.1, hx.2⟩)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_mul (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I J : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (I * J) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR I hI, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR J hJ, Ideal.span_mul_span']
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R hR _ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [Subalgebra.coe_mul]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul hx.2 hy.2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_pow (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (m : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (I ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact fun _ _ _ _ => Submodule.mem_top
  | succ m ih =>
    rw [pow_succ]
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_mul R hR ih hI

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.component_mul_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    {x t : R} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h : t * x ∈ I) (m : Fin r → ℤ) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m, hR t t.2 m⟩ : R) * x ∈ I := by
  obtain ⟨w, hw⟩ := hx
  have h1 := hI (t * x) h (m + w) (hR (t * x) (t * x).2 (m + w))
  have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m, hR t t.2 m⟩ : R) * x =
      ⟨single (m + w) (((t * x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (m + w)), hR (t * x) (t * x).2 (m + w)⟩ := by
    apply Subtype.ext
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (m + w)
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ w hw, add_sub_cancel_right]
  rw [e]
  exact h1

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_sInf (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (F : Set (Ideal R)) (hF : ∀ P ∈ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (sInf F) := by
  intro f hf n h
  rw [Submodule.mem_sInf] at hf ⊢
  exact fun P hP => hF P hP f (hf P hP) n h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_sInf R _ ?_
  rintro P ⟨_, hP, _⟩
  exact hP

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
