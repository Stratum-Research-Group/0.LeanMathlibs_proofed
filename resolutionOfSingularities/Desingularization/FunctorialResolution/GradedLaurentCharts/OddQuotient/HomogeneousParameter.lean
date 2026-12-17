import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.HomogeneousParameter
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartParameter_homogeneous (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht hz hn hy j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart
  split_ifs
  · exact ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart ..⟩
  · exact ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart ..⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.HomogeneousParameter
