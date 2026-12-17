import Desingularization.SemistableReduction.WeightedGaussCompletion.WoundMap
import Desingularization.SemistableReduction.WeightedGaussCompletion.WoundLinearSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem isWoundInvariance_of_woundInvariance {p : ℕ} [Fact p.Prime] (hWoundInvariance : UnipotentFrames.WoundInvariance.{u} p) : IsWoundInvariance.{u} p :=
  ⟨fun _ _ _ _ _ _ _ T _ _ _ u b M I hT hu hub hMd hMt hI =>
    WoundnessTransport.isWound_initialReductions_map_iff hWoundInvariance T u b M I hT hu hub hMd hMt hI,
   fun _ _ _ _ _ _ u c M M' I hu hc hM hM' hW hI =>
    WoundnessTransport.isWound_initialReductions_iff_of_dist_le_one hWoundInvariance u c M M' I hu hc hM hM' hW hI⟩

end Desingularization.SemistableReduction.AdditivePolynomials
