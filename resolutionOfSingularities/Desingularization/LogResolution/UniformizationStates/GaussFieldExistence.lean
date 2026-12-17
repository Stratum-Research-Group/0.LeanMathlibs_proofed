import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.PolydiscSeriesIntersection
import Desingularization.LogResolution.UniformizationStates.PolydiscGaussField
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness

theorem linearlyCompact : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u} := by
  intro j P _ _ hsph S hS hint hcvx hcl
  exact Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.iInter_polydiscSeries_nonempty_of_antitone j P hsph S hS hint hcvx hcl

theorem gaussFieldExists_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p := by
  intro j P _ _ _ hP
  exact ⟨CompletionPBasisSeries.polydiscGaussField j P hP⟩

end Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness
