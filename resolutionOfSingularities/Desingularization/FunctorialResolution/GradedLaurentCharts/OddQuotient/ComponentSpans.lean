import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialComponent_add (q : Fin r → ℤ) (f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component q (f + g) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component q f + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component q g := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, single_add]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_add (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (q : Fin r → ℤ) (x y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q (x + y) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q x + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q y :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialComponent_add q _ _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_sum (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (q : Fin r → ℤ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component])
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_add, ih]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_of_isHomogeneousOfDegree (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (q : Fin r → ℤ) (b : R) {h : R} {m : Fin r → ℤ}
    (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q (b * h) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (q - m) b * h := by
  apply Subtype.ext
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_subalgebraComponent, Subalgebra.coe_mul, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_subalgebraComponent]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous q (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) hh

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_span_of_homogeneous (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {d : ℕ} (y : Fin d → R) (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    {x : R} (hx : x ∈ Ideal.span (Set.range y)) (q : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q x ∈ Ideal.span (Set.range y) := by
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  obtain ⟨m, hm⟩ := hy j
  rw [smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_of_isHomogeneousOfDegree hR q _ hm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_notMem_mul_mem_span (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} [hPp : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P)
    {d : ℕ} (y : Fin d → R) (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    {f : R} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hfP : f ∈ P) :
    ∃ (s : R) (q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q ∧ s ∉ P ∧ s * f ∈ Ideal.span (Set.range y) := by
  have h1 : algebraMap R (Localization.AtPrime P) f ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f).2 hfP
  rw [← hrsp.1, Set.range_comp', ← Ideal.map_span] at h1
  obtain ⟨⟨x1, x2⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).1 h1
  rw [← map_mul] at hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).1 hx
  have ht : (c : R) * x2 ∉ P := P.primeCompl.mul_mem c.2 x2.2
  have htf : ((c : R) * x2) * f ∈ Ideal.span (Set.range y) := by
    rw [mul_assoc, mul_comm (x2 : R), hc]; exact Ideal.mul_mem_left _ _ x1.2
  obtain ⟨q, hq⟩ : ∃ q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q ((c : R) * x2) ∉ P := by
    by_contra hall
    push_neg at hall
    exact ht (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR ((c : R) * x2)]; exact Ideal.sum_mem _ fun q _ => hall q)
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q ((c : R) * x2), q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _, hq, ?_⟩
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_span_of_homogeneous hR y hy htf (q + m)
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_of_isHomogeneousOfDegree hR _ _ hf, add_sub_cancel_right] at this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
