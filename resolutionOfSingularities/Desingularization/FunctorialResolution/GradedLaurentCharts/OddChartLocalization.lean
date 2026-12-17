import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartContainment
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartLocalization
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartInclusion : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddBlowupChart D R c n := (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_oddChart D R c n)).toRingHom

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartInclusion_val (x : R) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartInclusion D R c n x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddBlowupChart D R c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = x := rfl

variable {D R c n}

variable (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddBlowupChart D R c n)) [Q.IsPrime]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartLocalizationMap : Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartInclusion D R c n)) →+* Localization.AtPrime Q :=
  Localization.localRingHom _ Q (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartInclusion D R c n) rfl

instance _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartLocalization_isLocalHom : IsLocalHom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddChartLocalizationMap Q) := Localization.isLocalHom_localRingHom _ _ _ _

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartLocalization
