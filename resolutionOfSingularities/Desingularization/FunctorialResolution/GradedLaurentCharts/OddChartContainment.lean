import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartContainment
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_oddChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddBlowupChart D R c n :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartContainment
