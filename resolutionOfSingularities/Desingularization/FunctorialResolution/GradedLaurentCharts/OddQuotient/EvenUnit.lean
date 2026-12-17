import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.EvenUnit
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_zeroPart_unit_of_even (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P : Ideal R} {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)}
    (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) {J : Ideal R} {f0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R} {s : R} {q : Fin r → ℤ}
    (hs : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q) (he : Even (q D)) (hsP : s ∉ P) (hsJ : s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R f0 ∈ J) :
    ∃ s0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, s0 ∉ P0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (s0 * f0) ∈ J := by
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s hs he, fun h => hsP ?_, ?_⟩
  · rw [← hc, Ideal.mem_comap] at h
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower ht s hs he]
    exact P.mul_mem_right _ h
  · rw [map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, mul_right_comm]
    exact J.mul_mem_right _ hsJ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.EvenUnit
