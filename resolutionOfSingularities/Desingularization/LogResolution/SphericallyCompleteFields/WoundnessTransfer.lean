import Desingularization.LogResolution.SphericallyCompleteFields.WoundnessUnderMap
import Desingularization.LogResolution.SphericallyCompleteFields.WoundnessUnderFrameChange
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem woundnessTransfer_of_woundnessInvariance {p : ℕ} [Fact p.Prime] (hWoundInvariance : WoundFrames.WoundnessInvariance.{u} p) : WoundnessTransfer.{u} p :=
  ⟨fun _ _ _ _ _ _ _ T _ _ _ u b M I hT hu hub hMd hMt hI =>
    WoundFrameReduction.isWound_frameReduction_iff_map hWoundInvariance T u b M I hT hu hub hMd hMt hI,
   fun _ _ _ _ _ _ u c M M' I hu hc hM hM' hW hI =>
    WoundFrameReduction.isWound_frameReduction_iff_of_isFrameDistLE hWoundInvariance u c M M' I hu hc hM hM' hW hI⟩

end Desingularization.LogResolution.AdditivePolynomials
