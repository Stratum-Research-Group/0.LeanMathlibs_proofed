import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MaximalFrame
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.InvariantFrame
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PairInvariance
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem pair_invariance {p : ℕ} [Fact p.Prime] (hAmb : ambientAlgebraicClosure.{u}) (hAm : amalgamation.{u}) :
    IsPairInvariant.{u} p :=
  PairInvariantFrame.pairInvariance_of hAmb hAm

theorem frame_invariance {p : ℕ} [Fact p.Prime] (hAmb : ambientAlgebraicClosure.{u}) (hAm : amalgamation.{u}) :
    IsFrameInvariant.{u} p :=
  PairInvariantFrame.frameInvariance_of_pairInvariance (pair_invariance hAmb hAm)

theorem frame_maximality : IsFrameMaximal.{u} := PairInvariantFrame.maximalFrame_exists

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
