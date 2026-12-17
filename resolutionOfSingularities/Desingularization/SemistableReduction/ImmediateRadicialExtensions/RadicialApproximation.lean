import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PerfectClosureTensorDistance
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
universe u

namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace IsometryExtension

lemma norm_sub_le_max_norm_sub {P : Type u} [NormedField P] [IsUltrametricDist P] (a b c : P) :
    ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have h := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

end IsometryExtension
end Desingularization.SemistableReduction.AlgClosedValuedFields
