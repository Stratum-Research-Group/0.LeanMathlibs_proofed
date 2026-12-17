import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.EvenUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.KrullDimension
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.spanFinrank_range_le {A : Type*} [CommRing A] {d : ℕ} (f : Fin d → A) :
    (Ideal.span (Set.range f)).spanFinrank ≤ d := by
  classical
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameter_mem {A : Type*} [CommRing A] {P : Ideal A} [P.IsPrime] {d : ℕ} {y : Fin d → A}
    (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (j : Fin d) : y j ∈ P := by
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P, ← hrsp.1]
  exact Ideal.subset_span ⟨j, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartParameter_mem (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {P : Ideal R} [P.IsPrime] {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0)
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht hz hn hy j ∈ P0 := by
  rw [← hc, Ideal.mem_comap]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart
  split_ifs
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]; exact P.mul_mem_right _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameter_mem hrsp j)
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]; exact P.mul_mem_right _ (P.mul_mem_left _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameter_mem hrsp j))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
