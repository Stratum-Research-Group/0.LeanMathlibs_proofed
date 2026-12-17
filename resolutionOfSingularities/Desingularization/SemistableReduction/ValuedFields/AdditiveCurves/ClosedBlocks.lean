import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SemistableProperties
universe u
namespace Desingularization.SemistableReduction.RegularModels

theorem AdditiveCurves.normalizationIsSemistable_of_infinitePerfectField (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    AdditiveCurves.Block k :=
  AdditiveCurves.CaseDecomposition.isSemistable_normalization k p

end Desingularization.SemistableReduction.RegularModels
