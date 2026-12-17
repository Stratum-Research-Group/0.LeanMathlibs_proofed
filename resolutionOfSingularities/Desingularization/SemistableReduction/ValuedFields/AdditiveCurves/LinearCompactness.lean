import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NestedLinearCompactness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeneratingFunction
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem isLinearlyCompact : IsLinearlyCompact.{u} := by
  intro j P _ _ hsph S hS hint hcvx hcl
  exact SeriesExpansion.isLinearlyCompact_of_nested j P hsph S hS hint hcvx hcl

theorem exists_generator {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsGlobalFrame k p := by
  intro j P _ _ _ hP
  exact ⟨SeriesExpansion.generatingFunction j P hP⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
