import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def transformedBasis : Prop := SatisfiedByAllFlatCharts k p fun {_ P _ _ _ _ _ η _ t j hj} _ Y => ∃ tt : Fin (j + 1) → Y.T.K',
  (∀ m, (tt m : P) = η (t (Fin.castLE hj m))) ∧ (∀ m, Y.tay' (tt m) = Y.β' m) ∧
  ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
