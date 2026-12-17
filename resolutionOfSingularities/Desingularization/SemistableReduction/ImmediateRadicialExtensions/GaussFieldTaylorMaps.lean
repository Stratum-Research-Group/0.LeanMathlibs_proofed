import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.PolydiscSeriesIntersection
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussFieldMonomials
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus

theorem nonempty_iInter_closedIntegralCosets : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u} := by
  intro j P _ _ hsph S hS hint hcvx hcl
  exact Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.iInter_polydiscSeries_nonempty_of_antitone j P hsph S hS hint hcvx hcl

theorem exists_gaussField_taylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p := by
  intro j P _ _ _ hP
  exact ⟨GaussFieldSeries.gaussFieldOfPolydisc j P hP⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus
