import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ClosedBlocks
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Slice
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BlockTensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableModelExistence

theorem exists_semistableModel (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    AdditiveCurves.AmbientSpaces k fun Ω _ _ w => LocalUniformization.TowerLocalUniformization k Ω w n :=
  AdditiveCurves.isTensorProduct_of_block k (AdditiveCurves.Slices.isNowhereDense p) (AdditiveCurves.Slices.slice p) (AdditiveCurves.isIntegral_of_bounded_coeffs (p := p))
    (AdditiveCurves.normalizationIsSemistable_of_infinitePerfectField k p) n

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableModelExistence
