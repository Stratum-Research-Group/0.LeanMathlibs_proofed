import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupChartHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAtPrimeEquiv
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitSummand
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
universe u

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices (D : Fin r) {d : ℕ} (y : Fin d → R) : Finset (Fin d) := by
  classical exact Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices {d : ℕ} (y : Fin d → R) (j : Fin d) : j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y ↔ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  classical simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices]

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
