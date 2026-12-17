import Desingularization.LogResolution.UniformizationStates.TensorDistance
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
universe u

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace FrobeniusPowerImage

lemma norm_sub_le_max_norm_sub {P : Type u} [NormedField P] [IsUltrametricDist P] (a b c : P) :
    ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have h := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

end FrobeniusPowerImage
end Desingularization.LogResolution.AlgClosedValuedFields
